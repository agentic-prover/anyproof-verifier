"""Gobra: a deductive verifier for Go, built on Viper (github.com/viperproject/gobra).

What is sent to Gobra is a new Go file: the function asked about, every function of the file it can
reach and the integer and bool constants of the file, each copied unchanged except that comments are
blanked, an unnamed result gets the name `apRes`, and Gobra annotations are inserted as comments. A
helper written with Go's own parser and type checker (`READER` below) decides what may be copied: it
is a list of what is allowed, and anything else is refused. The annotations are

  * `requires` and `ensures` printed from the written contract. Every integer term is converted to
    Gobra's unbounded `integer` type, so a clause is about mathematical integers. `//` and `%` are
    printed for a positive constant divisor only (Gobra's own `/` and `%` round as Go's do);
  * `decreases` on every function and loop: a proof here is total. The measure is guessed from the
    loop condition (`b - i` for `i < b`) or the recursive call, or taken from a `// decreases: E`
    comment above the loop or function. Gobra checks it, so a wrong guess can only lose a proof;
  * `invariant` from `// invariant:` comments directly above a loop, and a few that always hold for a
    counting loop. Gobra checks them;
  * access permissions. A slice parameter the function (or one it calls) writes to needs `acc(s)`,
    which excludes any overlap with another slice, so a function that writes is taken only when it has
    one slice parameter. Slices that are only read get `acc(s, 1/8)`, which allows them to overlap;
  * `assume` of facts of the types, at the start of each body: a parameter lies within its integer
    type, and the length of a slice fits in an int. Nothing else is assumed.

Facts about Gobra v26.09 established by experiment, and what is done about each:

  * Without `--overflow` integers are unbounded. With it, `a + b`, `x++`, `x *= 2`, `-x`, `a / b` (for
    the least value and -1), `s[i]++`, `len(s) + 1`, conversions such as `int32(x)`, arguments, indexes,
    `case` and `if` conditions are rejected when they may leave the type. `--overflow` is always passed.
  * ONE HOLE: the condition of a loop is checked only before the first iteration. With x = 1 and then
    x = MaxInt in the body, `for x+1 > 0` is taken to run for ever and `ensures false` is proved. So
    every operation of a loop condition that can leave its type is stated as an extra invariant.
  * A function without `decreases` that loops for ever satisfies `ensures false`; so `decreases` is on
    every function. `panic` must then be proved unreachable.
  * `break` and `continue` crash the overflow check, function-local constants and literals such as
    `1_000` are not implemented: reported as inconclusive.
  * The ghost index of a range loop has no value for an empty slice; the invariants printed allow for it.

Every run checks itself. The file also holds a copy of the target with the extra clause
`ensures false` and a function that returns `x + 1` with no bound on x. Gobra must report exactly those
two and nothing else. If the first verifies, no input meets the requires clauses (or Gobra is
inconsistent here); if the second does, overflow was not checked. In both cases nothing is proved.

Gobra prints no counterexample. A failed proof is reported as inconclusive with its message.
"""
import ast
import atexit
import json
import os
import re
import shutil
import signal
import subprocess
import tempfile
import threading

from .. import procs, backends, langtest
from ..langplugins import go as plug
from ..spec import _split_implies

SECONDS = 150
INTS = {"int8": (-2 ** 7, 2 ** 7 - 1), "int16": (-2 ** 15, 2 ** 15 - 1), "int32": (-2 ** 31, 2 ** 31 - 1),
        "int64": (-2 ** 63, 2 ** 63 - 1), "int": (-2 ** 63, 2 ** 63 - 1), "uint8": (0, 2 ** 8 - 1),
        "uint16": (0, 2 ** 16 - 1), "uint32": (0, 2 ** 32 - 1), "uint64": (0, 2 ** 64 - 1), "uint": (0, 2 ** 64 - 1)}
READ = "1/8"

READER = r'''package main

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/constant"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"strings"
)

type Var struct {
	Name string `json:"name"`
	Type string `json:"type"`
}
type Loop struct {
	At     int      `json:"at"`
	Line   int      `json:"line"`
	Vars   []Var    `json:"vars"`
	Needs  []string `json:"needs"`
	Holds  []string `json:"holds"`
	Meas   string   `json:"measure"`
	Range  string   `json:"range"`
	Index  string   `json:"index"`
	Body   int      `json:"body"`
	RangeV string   `json:"rangeval"`
}
type Fn struct {
	Name   string   `json:"name"`
	Line   int      `json:"line"`
	Start  int      `json:"start"`
	NameAt int      `json:"name_at"`
	Sig    int      `json:"sig"`
	Body   int      `json:"body"`
	End    int      `json:"end"`
	Params []Var    `json:"params"`
	Result *Var     `json:"result"`
	Loops  []Loop   `json:"loops"`
	Writes bool     `json:"writes"`
	Meas   string   `json:"measure"`
	Calls  []string `json:"calls"`
	Why    string   `json:"why"`
	Crash  string   `json:"crash"`
}
type Out struct {
	Why      string   `json:"why"`
	Fns      []*Fn    `json:"fns"`
	Consts   [][2]int `json:"consts"`
	Comments [][2]int `json:"comments"`
}

type no struct{ why string }

func stop(f string, a ...any) { panic(no{fmt.Sprintf(f, a...)}) }

var (
	fset  = token.NewFileSet()
	src   []byte
	info  = &types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Scopes: map[ast.Node]*types.Scope{}}
	pkg   *types.Package
	decls = map[string]*ast.FuncDecl{}
	words = map[string]bool{}
)

func off(p token.Pos) int { return fset.Position(p).Offset }
func text(n ast.Node) string { return string(src[off(n.Pos()):off(n.End())]) }

// typeOf gives "int", ..., "bool", "[]int", ... or "" for a type that is not taken.
func typeOf(t types.Type) string {
	switch u := types.Unalias(t).(type) {
	case *types.Basic:
		if u.Info()&types.IsInteger != 0 && u.Kind() != types.Uintptr && u.Kind() != types.UntypedRune {
			if u.Kind() == types.UntypedInt {
				return "int"
			}
			return types.Typ[u.Kind()].Name()
		}
		if u.Info()&types.IsBoolean != 0 {
			return "bool"
		}
	case *types.Slice:
		if e := typeOf(u.Elem()); e != "" && !strings.HasPrefix(e, "[]") {
			return "[]" + e
		}
	}
	return ""
}

type walker struct {
	fn     *Fn
	decl   *ast.FuncDecl
	params map[types.Object]bool
	mut    map[types.Object]bool
}

func (w *walker) typed(e ast.Expr) string {
	tv, ok := info.Types[e]
	if !ok {
		if id, is := e.(*ast.Ident); is && info.ObjectOf(id) != nil {
			return typeOf(info.ObjectOf(id).Type())
		}
		stop("an expression without a type")
	}
	t := typeOf(tv.Type)
	if t == "" {
		stop("a value of type %s", tv.Type)
	}
	if tv.Value != nil && tv.Value.Kind() != constant.Int && tv.Value.Kind() != constant.Bool {
		stop("a constant that is not an integer")
	}
	return t
}

func (w *walker) callee(c *ast.CallExpr) *types.Func {
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if f, is := info.Uses[id].(*types.Func); is {
			return f
		}
	}
	return nil
}

// slice accepts only a parameter of the function named as such.
func (w *walker) slice(e ast.Expr) *ast.Ident {
	id, ok := e.(*ast.Ident)
	if !ok || !w.params[info.Uses[id]] {
		stop("a slice that is not a parameter")
	}
	return id
}

func (w *walker) expr(e ast.Expr) {
	if strings.HasPrefix(w.typed(e), "[]") {
		stop("a slice used as a value")
	}
	switch x := e.(type) {
	case *ast.Ident:
		switch o := info.Uses[x].(type) {
		case *types.Var:
			if o.Parent() == pkg.Scope() {
				stop("the package variable %s", x.Name)
			}
		case *types.Const:
		default:
			stop("the name %s", x.Name)
		}
	case *ast.BasicLit:
		if x.Kind != token.INT {
			stop("a literal that is not an integer")
		}
	case *ast.ParenExpr:
		w.expr(x.X)
	case *ast.UnaryExpr:
		if x.Op != token.SUB && x.Op != token.ADD && x.Op != token.NOT {
			stop("the operator %s", x.Op)
		}
		w.expr(x.X)
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.EQL, token.NEQ, token.LSS, token.LEQ,
			token.GTR, token.GEQ, token.LAND, token.LOR:
		default:
			stop("the operator %s", x.Op)
		}
		w.expr(x.X)
		w.expr(x.Y)
	case *ast.IndexExpr:
		w.slice(x.X)
		w.expr(x.Index)
	case *ast.CallExpr:
		w.call(x, false)
	default:
		stop("the expression %.40s", text(e))
	}
}

// call: a function that writes to a slice may only be called on its own, so that the order in which
// the other operands are read does not matter.
func (w *walker) call(c *ast.CallExpr, alone bool) {
	if c.Ellipsis.IsValid() {
		stop("a call with ...")
	}
	if tv := info.Types[c.Fun]; tv.IsType() {
		if t := typeOf(tv.Type); t == "" || strings.HasPrefix(t, "[]") || len(c.Args) != 1 {
			stop("a conversion to %s", tv.Type)
		}
		w.expr(c.Args[0])
		return
	}
	if f := w.callee(c); f != nil {
		w.fn.Calls = append(w.fn.Calls, f.Name())
		if !alone {
			w.fn.Calls = append(w.fn.Calls, "="+f.Name())
		}
		for _, a := range c.Args {
			if strings.HasPrefix(w.typed(a), "[]") {
				w.slice(a)
			} else {
				w.expr(a)
			}
		}
		return
	}
	if id, ok := c.Fun.(*ast.Ident); ok {
		if b, is := info.Uses[id].(*types.Builtin); is && b.Name() == "len" {
			w.slice(c.Args[0])
			return
		}
	}
	stop("the call %.40s", text(c))
}

func (w *walker) target(e ast.Expr, define bool) {
	switch x := e.(type) {
	case *ast.Ident:
		if x.Name == "_" {
			return
		}
		o := info.ObjectOf(x)
		if v, ok := o.(*types.Var); !ok || v.Parent() == pkg.Scope() {
			stop("an assignment to %s", x.Name)
		}
		if t := typeOf(o.Type()); t == "" || strings.HasPrefix(t, "[]") {
			stop("an assignment to %s of type %s", x.Name, o.Type())
		}
		w.mut[o] = true
	case *ast.IndexExpr:
		w.slice(x.X)
		w.expr(x.Index)
		w.fn.Writes = true
	default:
		stop("an assignment to %.40s", text(e))
	}
}

func (w *walker) single(e ast.Expr) {
	if c, ok := e.(*ast.CallExpr); ok {
		w.typedValue(e)
		w.call(c, true)
		return
	}
	w.expr(e)
}

func (w *walker) typedValue(e ast.Expr) {
	if strings.HasPrefix(w.typed(e), "[]") {
		stop("a slice used as a value")
	}
}

func (w *walker) block(b *ast.BlockStmt) {
	for _, s := range b.List {
		w.stmt(s)
	}
}

func (w *walker) stmt(s ast.Stmt) {
	switch x := s.(type) {
	case nil, *ast.EmptyStmt:
	case *ast.BlockStmt:
		w.block(x)
	case *ast.ExprStmt:
		c, ok := x.X.(*ast.CallExpr)
		if !ok {
			stop("the statement %.40s", text(s))
		}
		if id, is := c.Fun.(*ast.Ident); is {
			if b, yes := info.Uses[id].(*types.Builtin); yes && b.Name() == "panic" {
				if l, lit := c.Args[0].(*ast.BasicLit); lit && l.Kind == token.STRING && !strings.Contains(l.Value, "@") {
					return
				}
				stop("a panic with a computed value")
			}
		}
		if w.callee(c) == nil {
			stop("the statement %.40s", text(s))
		}
		w.call(c, true)
	case *ast.AssignStmt:
		switch x.Tok {
		case token.ASSIGN, token.DEFINE, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN:
		default:
			stop("the operator %s", x.Tok)
		}
		if len(x.Lhs) != len(x.Rhs) {
			stop("an assignment from a call with several results")
		}
		for _, l := range x.Lhs {
			w.target(l, x.Tok == token.DEFINE)
		}
		_, plain := x.Lhs[0].(*ast.Ident)
		for _, r := range x.Rhs {
			if len(x.Rhs) == 1 && plain && (x.Tok == token.ASSIGN || x.Tok == token.DEFINE) {
				w.single(r)
			} else {
				w.expr(r)
			}
		}
	case *ast.IncDecStmt:
		w.target(x.X, false)
	case *ast.IfStmt:
		w.stmt(x.Init)
		w.expr(x.Cond)
		w.block(x.Body)
		w.stmt(x.Else)
	case *ast.ReturnStmt:
		for _, r := range x.Results {
			w.single(r)
		}
	case *ast.DeclStmt:
		g := x.Decl.(*ast.GenDecl)
		if g.Tok == token.CONST {
			w.fn.Crash = "constants declared inside a function"
			return
		}
		if g.Tok != token.VAR {
			stop("a %s declaration in a function", g.Tok)
		}
		for _, sp := range g.Specs {
			v := sp.(*ast.ValueSpec)
			for _, n := range v.Names {
				w.target(n, true)
			}
			if len(v.Values) != 0 && len(v.Values) != len(v.Names) {
				stop("a declaration from a call with several results")
			}
			for _, e := range v.Values {
				w.expr(e)
			}
		}
	case *ast.SwitchStmt:
		w.stmt(x.Init)
		if x.Tag != nil {
			w.expr(x.Tag)
		}
		for _, c := range x.Body.List {
			cc := c.(*ast.CaseClause)
			for _, e := range cc.List {
				w.expr(e)
			}
			for _, b := range cc.Body {
				w.stmt(b)
			}
		}
	case *ast.BranchStmt:
		if x.Tok == token.GOTO || x.Tok == token.FALLTHROUGH || x.Label != nil {
			stop("%s", text(s))
		}
		w.fn.Crash = x.Tok.String() + " statements"
	case *ast.ForStmt:
		w.stmt(x.Init)
		if x.Cond != nil {
			w.expr(x.Cond)
		}
		w.stmt(x.Post)
		w.block(x.Body)
		w.loop(x)
	case *ast.RangeStmt:
		if t := w.typed(x.X); !strings.HasPrefix(t, "[]") {
			stop("range over a value that is not a slice")
		}
		id := w.slice(x.X)
		if x.Tok == token.ASSIGN {
			stop("a range loop that assigns to variables declared before it")
		}
		for _, v := range []ast.Expr{x.Key, x.Value} {
			if v != nil {
				w.target(v, true)
			}
		}
		w.block(x.Body)
		l := Loop{At: off(x.Pos()), Line: fset.Position(x.Pos()).Line, Range: id.Name, Body: off(x.Body.Lbrace), Vars: w.scope(x.Pos())}
		if k, ok := x.Key.(*ast.Ident); ok && k.Name != "_" {
			l.Index = k.Name
		}
		if k, ok := x.Value.(*ast.Ident); ok && k.Name != "_" {
			l.RangeV = k.Name
		}
		w.fn.Loops = append(w.fn.Loops, l)
	default:
		stop("the statement %.40s", text(s))
	}
}

// scope lists the variables that can be named at a position.
func (w *walker) scope(p token.Pos) []Var {
	out, seen := []Var{}, map[string]bool{}
	for s := pkg.Scope().Innermost(p); s != nil && s != pkg.Scope(); s = s.Parent() {
		for _, n := range s.Names() {
			o := s.Lookup(n)
			if v, ok := o.(*types.Var); ok && !seen[n] && (v.Pos() < p) {
				seen[n] = true
				if t := typeOf(v.Type()); t != "" {
					out = append(out, Var{n, t})
				}
			}
		}
	}
	return out
}

// exact prints an expression of a loop condition over unbounded integers.
func (w *walker) exact(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.ParenExpr:
		return w.exact(x.X)
	case *ast.UnaryExpr:
		return "(" + x.Op.String() + w.exact(x.X) + ")"
	case *ast.BinaryExpr:
		return "(" + w.exact(x.X) + " " + x.Op.String() + " " + w.exact(x.Y) + ")"
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			return w.exact(x.Args[0])
		}
		if w.callee(x) != nil {
			stop("a call in a loop condition")
		}
	}
	if typeOf(info.Types[e].Type) == "bool" {
		return text(e)
	}
	return "integer(" + text(e) + ")"
}

// needs lists, for a loop condition, that no operation in it leaves its type.
func (w *walker) needs(e ast.Expr, guard string, out *[]string) {
	add := func() {
		b, ok := types.Unalias(info.Types[e].Type).(*types.Basic)
		if !ok || info.Types[e].Value != nil {
			return
		}
		t := typeOf(b)
		if t == "bool" || t == "" {
			return
		}
		*out = append(*out, fmt.Sprintf("%s\x00%s\x00%s", guard, t, w.exact(e)))
	}
	switch x := e.(type) {
	case *ast.ParenExpr:
		w.needs(x.X, guard, out)
	case *ast.UnaryExpr:
		w.needs(x.X, guard, out)
		add()
	case *ast.BinaryExpr:
		w.needs(x.X, guard, out)
		switch x.Op {
		case token.LAND:
			w.needs(x.Y, guard+w.exact(x.X)+" ==> ", out)
		case token.LOR:
			w.needs(x.Y, guard+"!"+w.exact(x.X)+" ==> ", out)
		default:
			w.needs(x.Y, guard, out)
			add()
		}
	case *ast.IndexExpr:
		w.needs(x.Index, guard, out)
	case *ast.CallExpr:
		for _, a := range x.Args {
			if !strings.HasPrefix(w.typed(a), "[]") {
				w.needs(a, guard, out)
			}
		}
		if info.Types[x.Fun].IsType() {
			add()
		}
	}
}

func (w *walker) assigned(o types.Object, n ast.Node) bool {
	hit := false
	is := func(e ast.Expr) {
		if id, ok := e.(*ast.Ident); ok && info.ObjectOf(id) == o {
			hit = true
		}
	}
	ast.Inspect(n, func(m ast.Node) bool {
		switch x := m.(type) {
		case *ast.AssignStmt:
			for _, l := range x.Lhs {
				is(l)
			}
		case *ast.IncDecStmt:
			is(x.X)
		}
		return true
	})
	return hit
}

func (w *walker) loop(x *ast.ForStmt) {
	at := x.Body.Lbrace
	l := Loop{At: off(x.Pos()), Line: fset.Position(x.Pos()).Line, Body: off(x.Body.Lbrace), Needs: []string{}, Holds: []string{}, Vars: w.scope(at)}
	if x.Cond != nil {
		w.needs(x.Cond, "", &l.Needs)
		c := ast.Unparen(x.Cond)
		for {
			b, ok := c.(*ast.BinaryExpr)
			if !ok || b.Op != token.LAND {
				break
			}
			c = ast.Unparen(b.X)
		}
		if b, ok := c.(*ast.BinaryExpr); ok {
			lo, hi, more := text(b.X), text(b.Y), ""
			switch b.Op {
			case token.LEQ, token.GEQ:
				more = " + 1"
			}
			switch b.Op {
			case token.LSS, token.LEQ:
				l.Meas = "(" + hi + ") - (" + lo + ")" + more
			case token.GTR, token.GEQ:
				l.Meas = "(" + lo + ") - (" + hi + ")" + more
			}
			// for i := A; i < B; i++ with i and B unchanged in the body: these always hold
			as, _ := x.Init.(*ast.AssignStmt)
			post, _ := x.Post.(*ast.IncDecStmt)
			id, _ := b.X.(*ast.Ident)
			if as != nil && as.Tok == token.DEFINE && len(as.Lhs) == 1 && post != nil && post.Tok == token.INC && id != nil && (b.Op == token.LSS || b.Op == token.LEQ) {
				i, _ := as.Lhs[0].(*ast.Ident)
				p, _ := post.X.(*ast.Ident)
				first := info.Types[as.Rhs[0]].Value
				if i != nil && p != nil && info.Defs[i] != nil && info.ObjectOf(id) == info.Defs[i] && info.ObjectOf(p) == info.Defs[i] && first != nil && !w.assigned(info.Defs[i], x.Body) {
					a := first.ExactString()
					l.Holds = append(l.Holds, "("+a+") <= integer("+i.Name+")")
					stable := false
					switch h := b.Y.(type) {
					case *ast.Ident:
						stable = !w.assigned(info.ObjectOf(h), x.Body)
					case *ast.BasicLit:
						stable = true
					case *ast.CallExpr:
						if f, is := h.Fun.(*ast.Ident); is {
							bi, yes := info.Uses[f].(*types.Builtin)
							stable = yes && bi.Name() == "len"
						}
					}
					if stable {
						top := "integer(" + hi + ")" + more
						l.Holds = append(l.Holds, "(("+a+") <= "+top+") ==> (integer("+i.Name+") <= "+top+")")
					}
				}
			}
		}
	}
	w.fn.Loops = append(w.fn.Loops, l)
}

func take(d *ast.FuncDecl) (fn *Fn) {
	fn = &Fn{Name: d.Name.Name, Line: fset.Position(d.Pos()).Line, Start: off(d.Pos()), NameAt: off(d.Name.Pos()), Loops: []Loop{}, Params: []Var{}, Calls: []string{}, End: off(d.End())}
	defer func() {
		if r := recover(); r != nil {
			if n, ok := r.(no); ok {
				fn.Why = n.why
				return
			}
			panic(r)
		}
	}()
	if d.Recv != nil {
		stop("a method")
	}
	if d.Type.TypeParams != nil {
		stop("type parameters")
	}
	if d.Body == nil {
		stop("a function without a body")
	}
	fn.Body = off(d.Body.Lbrace)
	fn.Sig = off(d.Type.Params.Closing) + 1
	w := &walker{fn: fn, decl: d, params: map[types.Object]bool{}, mut: map[types.Object]bool{}}
	for _, f := range d.Type.Params.List {
		if _, variadic := f.Type.(*ast.Ellipsis); variadic {
			stop("a variadic parameter")
		}
		t := typeOf(info.Types[f.Type].Type)
		if t == "" {
			stop("a parameter of type %s", text(f.Type))
		}
		if len(f.Names) == 0 {
			fn.Params = append(fn.Params, Var{"_", t})
		}
		for _, n := range f.Names {
			fn.Params = append(fn.Params, Var{n.Name, t})
			if o := info.Defs[n]; o != nil {
				w.params[o] = true
			}
		}
	}
	if r := d.Type.Results; r != nil && len(r.List) > 0 {
		if len(r.List) != 1 || len(r.List[0].Names) > 1 {
			stop("several results")
		}
		t := typeOf(info.Types[r.List[0].Type].Type)
		if t == "" || strings.HasPrefix(t, "[]") {
			stop("a result of type %s", text(r.List[0].Type))
		}
		fn.Result = &Var{"", t}
		if len(r.List[0].Names) == 1 {
			fn.Result.Name = r.List[0].Names[0].Name
			if fn.Result.Name == "_" {
				stop("a result named _")
			}
		}
	}
	// names: nothing may hide a function of the file, a name Go declares or a word of Gobra
	ast.Inspect(d, func(n ast.Node) bool {
		id, ok := n.(*ast.Ident)
		if !ok || id.Name == "_" {
			return true
		}
		o := info.Defs[id]
		if o == nil {
			return true
		}
		_, isFn := o.(*types.Func)
		if types.Universe.Lookup(id.Name) != nil || words[id.Name] || strings.HasPrefix(id.Name, "ap") || (!isFn && pkg.Scope().Lookup(id.Name) != nil) {
			stop("the name %s", id.Name)
		}
		return true
	})
	w.block(d.Body)
	// a measure for direct recursion: the first integer parameter that changes in a recursive call
	ast.Inspect(d.Body, func(n ast.Node) bool {
		if c, ok := n.(*ast.CallExpr); ok && fn.Meas == "" {
			if f := w.callee(c); f != nil && f.Name() == fn.Name {
				for i, a := range c.Args {
					if i < len(fn.Params) && fn.Params[i].Name != "_" && !strings.HasPrefix(fn.Params[i].Type, "[]") && fn.Params[i].Type != "bool" && text(a) != fn.Params[i].Name {
						fn.Meas = fn.Params[i].Name
						break
					}
				}
			}
		}
		return true
	})
	return fn
}

func main() {
	out := Out{Fns: []*Fn{}, Consts: [][2]int{}, Comments: [][2]int{}}
	defer func() {
		if r := recover(); r != nil {
			n, ok := r.(no)
			if !ok {
				panic(r)
			}
			out = Out{Why: n.why}
		}
		b, _ := json.Marshal(out)
		os.Stdout.Write(b)
	}()
	for _, x := range strings.Fields(os.Args[2]) {
		words[x] = true
	}
	src, _ = os.ReadFile(os.Args[1])
	f, err := parser.ParseFile(fset, "unit.go", src, parser.ParseComments|parser.SkipObjectResolution)
	if err != nil {
		stop("the file does not parse: %v", err)
	}
	for _, g := range f.Comments {
		for _, c := range g.List {
			out.Comments = append(out.Comments, [2]int{off(c.Pos()), off(c.Pos()) + len(c.Text)})
		}
	}
	// errors elsewhere in the file (an import that is not loaded) do not matter; one in a function taken does
	bad := []token.Pos{}
	conf := types.Config{Error: func(e error) { bad = append(bad, e.(types.Error).Pos) }, Sizes: types.SizesFor("gc", "amd64")}
	pkg, _ = conf.Check("p", fset, []*ast.File{f}, info)
	broken := func(n ast.Node) bool {
		for _, p := range bad {
			if n.Pos() <= p && p <= n.End() {
				return true
			}
		}
		return false
	}
	for _, d := range f.Decls {
		switch x := d.(type) {
		case *ast.FuncDecl:
			fn := &Fn{Name: x.Name.Name, Why: "it does not type-check on its own"}
			if !broken(x) {
				fn = take(x)
			}
			out.Fns = append(out.Fns, fn)
		case *ast.GenDecl:
			if x.Tok != token.CONST || broken(x) {
				continue
			}
			good := true
			for _, s := range x.Specs {
				for _, n := range s.(*ast.ValueSpec).Names {
					o := info.Defs[n]
					if o == nil || typeOf(o.Type()) == "" || words[n.Name] || strings.HasPrefix(n.Name, "ap") || types.Universe.Lookup(n.Name) != nil {
						good = n.Name == "_" && good
					}
				}
				for _, v := range s.(*ast.ValueSpec).Values {
					ast.Inspect(v, func(m ast.Node) bool {
						if e, ok := m.(ast.Expr); ok {
							if tv, has := info.Types[e]; has && tv.IsValue() && (typeOf(tv.Type) == "" || tv.Value == nil) {
								good = false
							}
						}
						return true
					})
				}
			}
			if good {
				out.Consts = append(out.Consts, [2]int{off(x.Pos()), off(x.End())})
			}
		}
	}
}
'''

# names that mean something in a Gobra annotation (or that this module writes)
WORDS = ("acc adt assert assume atomic auto axiom assigned before by case captured cap decreases dict domain else ensures "
         "exhale exists explains false fold forall friendPkg func get ghost gomap gpointer implements import in inhale "
         "init integer interface intersection invariant invariants key len let low main match memory mset none "
         "nil old opaque opensInvariants option outline package perm pred predicate preserves pure range refute rel "
         "requires result reveal seq set setminus some struct subset trusted true type typeOf unfold unfolding union "
         "unique unity where wildcard with without write writePerm noPerm none asserting domain backend hyperFunc mayInit "
         "closed uninterp isComparable fst snd left right PredTrue proof single share exclusive critical open").split()


class No(Exception):
    """The contract cannot be stated exactly, or the function is outside what is taken."""


class Clause:
    """Prints a clause of the contract language as a Gobra condition over unbounded integers."""

    def __init__(self, env, result=None, rename=None, old=True):
        self.env, self.result, self.rename, self.old = env, result, rename or {}, old
        self.bound = []

    def clause(self, text):
        sp = _split_implies(text)
        if sp:
            return "(%s ==> %s)" % (self.clause(sp[0]), self.clause(sp[1]))
        try:
            tree = ast.parse(langtest.c_ops(text.strip()), mode="eval").body
        except (SyntaxError, ValueError):
            raise No("a clause that is not an expression of the clause language")
        return self.cond(tree)

    def cond(self, n):
        k, t = self.go(n)
        if k != "bool":
            raise No("a value where a condition is needed")
        return t

    def num(self, n):
        k, t = self.go(n)
        if k != "int":
            raise No("a value where a number is needed")
        return t

    def seq(self, n):
        k, t = self.go(n)
        if not k.startswith("[]"):
            raise No("a value where a slice is needed")
        return k, t

    @staticmethod
    def divisor(n):
        if isinstance(n, ast.Constant) and type(n.value) is int and n.value > 0:
            return n.value
        raise No("division by something that is not a positive constant")

    @staticmethod
    def floor(a, d):
        return "(%s >= 0 ? %s / %d : (%s - %d) / %d)" % (a, a, d, a, d - 1, d)

    def quantifier(self, every, var, lo, hi, body):
        """`body` is called with the variable in scope."""
        if not re.fullmatch(r"[A-Za-z]\w*", var) or var in self.env or var in self.bound or var in WORDS or var.startswith(
                "ap") or var in INTS or var == "bool":
            raise No("the bound name %s" % var)
        self.bound.append(var)
        try:
            inner = body()
        finally:
            self.bound.pop()
        return "bool", "(%s %s integer :: (%s <= %s && %s < %s) %s %s)" % (
            "forall" if every else "exists", var, lo, var, var, hi, "==>" if every else "&&", inner)

    def go(self, n):
        if isinstance(n, ast.Constant):
            if type(n.value) is bool:
                return "bool", "true" if n.value else "false"
            if type(n.value) is int and n.value >= 0:
                return "int", "integer(%d)" % n.value
            raise No("a constant in a clause")
        if isinstance(n, ast.Name):
            if n.id in self.bound:
                return "int", n.id
            if n.id == "result":
                if self.result is None:
                    raise No("result where there is none")
                kind, text = self.result["type"], self.result["name"]
            elif n.id in self.rename:
                return self.rename[n.id]
            elif n.id in self.env:
                kind, text = self.env[n.id], n.id
            else:
                raise No("the name %s in a clause" % n.id)
            return ("int", "integer(%s)" % text) if kind in INTS else (kind, text)
        if isinstance(n, ast.BinOp):
            a = self.num(n.left)
            if isinstance(n.op, ast.FloorDiv):
                return "int", self.floor(a, self.divisor(n.right))
            if isinstance(n.op, ast.Mod):
                d = self.divisor(n.right)
                return "int", "(%s - %d * %s)" % (a, d, self.floor(a, d))
            op = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(n.op))
            if op is None:
                raise No("an operator in a clause")
            return "int", "(%s %s %s)" % (a, op, self.num(n.right))
        if isinstance(n, ast.UnaryOp):
            if isinstance(n.op, ast.Not):
                return "bool", "(!%s)" % self.cond(n.operand)
            if isinstance(n.op, ast.USub):
                return "int", "(integer(0) - %s)" % self.num(n.operand)
            raise No("an operator in a clause")
        if isinstance(n, ast.BoolOp):
            return "bool", "(%s)" % (" && " if isinstance(n.op, ast.And) else " || ").join(self.cond(v) for v in n.values)
        if isinstance(n, ast.Compare):
            terms, parts = [self.go(x) for x in [n.left] + list(n.comparators)], []
            ops = {ast.Eq: "==", ast.NotEq: "!=", ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">="}
            for i, o in enumerate(n.ops):
                (ka, a), (kb, b) = terms[i], terms[i + 1]
                if type(o) not in ops or ka != kb or ka not in ("int", "bool") or (
                        ka == "bool" and type(o) not in (ast.Eq, ast.NotEq)):
                    raise No("a comparison in a clause")
                parts.append("(%s %s %s)" % (a, ops[type(o)], b))
            return "bool", "(%s)" % " && ".join(parts)
        if isinstance(n, ast.IfExp):
            c, (ka, a), (kb, b) = self.cond(n.test), self.go(n.body), self.go(n.orelse)
            if ka != kb or ka not in ("int", "bool"):
                raise No("branches of different kinds")
            return ka, "(%s ? %s : %s)" % (c, a, b)
        if isinstance(n, ast.Subscript):
            k, s = self.seq(n.value)
            i = self.num(n.slice)
            return ("bool", "%s[%s]" % (s, i)) if k == "[]bool" else ("int", "integer(%s[%s])" % (s, i))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and not n.keywords:
            return self.call(n.func.id, n.args)
        raise No("a form the clause language has but this translation does not: %s" % ast.unparse(n)[:50])

    def call(self, f, a):
        if f == "len" and len(a) == 1:
            return "int", "integer(len(%s))" % self.seq(a[0])[1]
        if f == "old" and len(a) == 1 and self.old:
            k, t = self.go(a[0])
            if k not in ("int", "bool"):
                raise No("old of a slice")
            return k, "old(%s)" % t
        if f == "implies" and len(a) == 2:
            return "bool", "(%s ==> %s)" % (self.cond(a[0]), self.cond(a[1]))
        if f in ("min", "max") and len(a) == 2:
            x, y = self.num(a[0]), self.num(a[1])
            return "int", "(%s %s %s ? %s : %s)" % (x, "<=" if f == "min" else ">=", y, x, y)
        if f == "abs" and len(a) == 1:
            x = self.num(a[0])
            return "int", "(%s < 0 ? integer(0) - %s : %s)" % (x, x, x)
        if f in ("tdiv", "rem") and len(a) == 2:
            return "int", "(%s %s %d)" % (self.num(a[0]), "/" if f == "tdiv" else "%", self.divisor(a[1]))
        if f in ("forall", "exists") and len(a) == 4 and isinstance(a[0], ast.Name):
            return self.quantifier(f == "forall", a[0].id, self.num(a[1]), self.num(a[2]), lambda: self.cond(a[3]))
        if f in ("all", "any") and len(a) == 1 and isinstance(a[0], ast.GeneratorExp) and len(a[0].generators) == 1:
            g = a[0].generators[0]
            if isinstance(g.target, ast.Name) and not g.ifs and not g.is_async and isinstance(g.iter, ast.Call) and isinstance(
                    g.iter.func, ast.Name) and g.iter.func.id == "range" and len(g.iter.args) in (1, 2) and not g.iter.keywords:
                lo = self.num(g.iter.args[0]) if len(g.iter.args) == 2 else "integer(0)"
                return self.quantifier(f == "all", g.target.id, lo, self.num(g.iter.args[-1]), lambda: self.cond(a[0].elt))
        raise No("the form %s(...) in a clause" % f)


def measure(text, names):
    """A `// decreases:` expression, printed with Go's own integers."""
    try:
        tree = ast.parse(text.strip(), mode="eval").body
    except (SyntaxError, ValueError):
        return None

    def go(n):
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return str(n.value)
        if isinstance(n, ast.Name) and n.id in names:
            return n.id
        if isinstance(n, ast.BinOp) and type(n.op) in (ast.Add, ast.Sub, ast.Mult):
            return "(%s %s %s)" % (go(n.left), {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}[type(n.op)], go(n.right))
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "len" and len(
                n.args) == 1 and isinstance(n.args[0], ast.Name) and n.args[0].id in names:
            return "len(%s)" % n.args[0].id
        raise No("the measure")
    try:
        return go(tree)
    except No:
        return None


HINT = re.compile(r"^\s*//+\s*(?:anyproof\s*:?\s*)?(invariant|decreases)\s*:\s*(.+?)\s*$")


def hints(rows, line):
    """The `// invariant:` and `// decreases:` comments directly above a line."""
    out, i = {"invariant": [], "decreases": []}, line - 2
    while i >= 0 and re.match(r"^\s*//", rows[i]):
        m = HINT.match(rows[i])
        if m:
            out[m.group(1)].insert(0, m.group(2))
        i -= 1
    return out


def written(rows, line):
    """The contract in the comments directly above a function, or None when it has another kind of clause."""
    from .. import project
    spec, i = {}, line - 2
    while i >= 0 and project.LEAD.match(rows[i]):
        m = project.CLAUSE.match(rows[i])
        if m:
            spec.setdefault(m.group(1), []).insert(0, m.group(2))
        elif project.RAISES.match(rows[i]):
            return None
        i -= 1
    return spec


class Reader:
    """The Go helper, built once per process."""
    exe, lock = None, threading.Lock()

    @classmethod
    def build(cls, env):
        with cls.lock:
            if cls.exe is not None:
                return
            go = backends.find_tool("go")
            if not go:
                raise OSError("go is not installed")
            d = tempfile.mkdtemp(prefix="ap-gobra-")
            atexit.register(shutil.rmtree, d, True)
            with open(os.path.join(d, "main.go"), "w", encoding="utf-8") as fh:
                fh.write(READER)
            with open(os.path.join(d, "go.mod"), "w", encoding="utf-8") as fh:
                fh.write("module apreader\n\ngo 1.22\n")
            r = procs.call([go, "build", "-o", "reader", "."], cwd=d, env=env, capture_output=True, text=True,
                               timeout=300, stdin=subprocess.DEVNULL)
            if r.returncode != 0:
                raise OSError("the Go reader could not be built: %s" % r.stderr.strip()[:200])
            cls.exe = os.path.join(d, "reader")

    @classmethod
    def read(cls, text):
        env = plug.LANGUAGE.environment(None)
        cls.build(env)
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "unit.go")
            with open(path, "wb") as fh:
                fh.write(text.encode("utf-8"))
            r = procs.call([cls.exe, path, " ".join(WORDS)], capture_output=True, text=True, timeout=30,
                               stdin=subprocess.DEVNULL, env=env)
        if r.returncode != 0:
            raise OSError("the Go reader stopped: %s" % r.stderr.strip()[:200])
        return json.loads(r.stdout)


def bounds(kind, term):
    lo, hi = INTS[kind]
    return "(%d <= %s && %s <= %d)" % (lo, term, term, hi)


def generate(text, func, spec):
    """The Go file for Gobra, and the lines on which it must report an error. Raises No."""
    if set(k for k, v in (spec or {}).items() if v) - {"requires", "ensures"}:
        raise No("a contract with more than requires and ensures clauses")
    if "\r" in text:
        raise No("carriage returns in the file")
    seen = Reader.read(text)
    if seen["why"]:
        raise No(seen["why"])
    fns = {}
    for f in seen["fns"]:
        if f["name"] in fns:
            raise No("a name declared twice")
        fns[f["name"]] = f
    if func not in fns:
        raise No("the function was not found")
    taken, todo = [], [func]
    while todo:
        name = todo.pop()
        if name in taken:
            continue
        f = fns.get(name)
        if f is None or f["why"]:
            raise No("%s: %s" % (name, f["why"] if f else "not found"))
        taken.append(name)
        todo += [c for c in f["calls"] if not c.startswith("=")]
    # a function that calls one that writes to a slice may write itself
    writes, more = {n for n in taken if fns[n]["writes"]}, True
    while more:
        more = {n for n in taken if n not in writes and any(
            c.lstrip("=") in writes and any(p["type"].startswith("[]") for p in fns[n]["params"]) for c in fns[n]["calls"])}
        writes |= more
    for n in taken:
        if any("=" + w in fns[n]["calls"] for w in writes):
            raise No("a call that writes to a slice inside a larger expression")
        if n in writes and sum(p["type"].startswith("[]") for p in fns[n]["params"]) > 1:
            raise No("%s writes to a slice and has several slice parameters, which may overlap" % n)
    data = bytearray(text.encode("utf-8"))
    for a, b in seen["comments"]:
        for i in range(a, b):
            if data[i] not in (10, 13):
                data[i] = 32
    rows = text.split("\n")
    out, where, translated = ["package p"], {}, {}
    for a, b in seen["consts"]:
        out.append(bytes(data[a:b]).decode("utf-8"))

    def emit(f, name, spec_, impossible):
        """Append one function; returns the generated line of the added `ensures false`."""
        env = {p["name"]: p["type"] for p in f["params"] if p["name"] != "_"}
        if "result" in env:
            raise No("a parameter named result")
        result = dict(f["result"], name=f["result"]["name"] or "apRes") if f["result"] else None
        req = [Clause(env, None, old=False).clause(c) for c in spec_.get("requires") or []]
        ens = [Clause(env, result).clause(c) for c in spec_.get("ensures") or []]
        share = "acc(%s)" if f["name"] in writes else "acc(%%s, %s)" % READ
        perms = [share % p for p, t in env.items() if t.startswith("[]")]
        head = ["//@ requires %s" % c for c in perms + req] + ["//@ ensures %s" % c for c in perms + ens]
        if impossible:
            head.append("//@ ensures false")
        own = hints(rows, f["line"])["decreases"]
        m = measure(own[-1], env) if own else f["measure"]
        head.append(("//@ decreases %s" % (m or "")).rstrip())
        facts = [bounds(t, "integer(%s)" % p) for p, t in env.items() if t in INTS]
        facts += ["integer(len(%s)) <= %d" % (p, INTS["int"][1]) for p, t in env.items() if t.startswith("[]")]
        # the insertions into the copied text, last one first
        put = [(f["body"] + 1, 0, "\n" + "".join("//@ assume %s\n" % x for x in facts))]
        for i, l in enumerate(f["loops"]):
            put += loop(l, i, env, perms)
        if f["result"] and not f["result"]["name"]:
            piece = bytes(data[f["sig"]:f["body"]]).decode("utf-8").strip()
            put.append((f["sig"], f["body"] - f["sig"], " (apRes %s) " % (piece[1:-1] if piece.startswith("(") else piece)))
        put.append((f["name_at"], len(f["name"].encode()), name))
        body = bytes(data)
        end = f["end"]
        for at, cut, new in sorted(put, reverse=True):
            body = body[:at] + new.encode("utf-8") + body[at + cut:]
            end += len(new.encode("utf-8")) - cut
        start = "\n".join(out).count("\n") + 2
        out.append("\n".join(head) + "\n" + body[f["start"]:end].decode("utf-8"))
        for k in range(start, "\n".join(out).count("\n") + 2):
            where[k] = name
        if name == func:
            translated.update(requires=req, ensures=ens)
        return start + next(i for i, h in enumerate(head) if h == "//@ ensures false") if impossible else None

    def loop(l, i, env, perms):
        names = dict({v["name"]: v["type"] for v in l["vars"]})
        rename, ghost = {}, "apI%d" % i
        if l["range"]:
            size = "integer(len(%s))" % l["range"]
            count = "(%s == 0 ? integer(0) : integer(%s))" % (size, ghost)
            if l["index"]:
                rename[l["index"]] = ("int", count)       # in an invariant: how many elements are done
        given = hints(rows, l["line"])
        lines = ["invariant %s" % p for p in perms]
        if l["range"]:
            lines.append("invariant 0 <= %s && %s <= %s" % (count, count, size))
        lines += ["invariant %s" % h for h in l["holds"] or []]
        for c in given["invariant"]:
            try:
                lines.append("invariant %s" % Clause(names, None, rename, old=False).clause(c))
            except No as e:
                raise Hint("the loop invariant `%s` was not understood: %s" % (c[:60], e))
        for need in l["needs"] or []:
            guard, kind, term = need.split("\0")
            lines.append("invariant %s%s" % (guard, bounds(kind, term)))
        m = "len(%s) - %s" % (l["range"], ghost) if l["range"] else l["measure"]
        if given["decreases"] and not l["range"]:
            m = measure(given["decreases"][-1], names) or m
        if not m:
            raise Hint("no measure for the loop on line %d was found; write `// decreases: E` above it" % l["line"])
        lines.append("decreases %s" % m)
        put = [(l["at"], 0, "\n" + "".join("//@ %s\n" % x for x in lines))]
        if l["range"]:
            put.append((l["body"], 0, "/*@ with %s @*/ " % ghost))
        return put

    crash = [(n, fns[n]["crash"]) for n in taken if fns[n]["crash"]]
    impossible, carried = None, []
    for n in sorted(taken, key=lambda x: fns[x]["start"]):
        f = fns[n]
        if n == func:
            emit(f, n, spec or {}, False)
            impossible = emit(f, "apImpossible", spec or {}, True)
            continue
        own = written(rows, f["line"])
        try:
            size = len(out)
            emit(f, n, own or {}, False)
            if own:
                carried.append(n)
        except No:
            del out[size:]
            if not own:
                raise
            emit(f, n, {}, False)           # carried without its contract: it must be safe for every input
    if crash:
        raise Hint("Gobra's overflow check does not support %s (in %s)" % (crash[0][1], crash[0][0]))
    out.append("//@ decreases\nfunc apWraps(x int) (apRes int) {\n\treturn x + 1\n}\n")
    program = "\n".join(out)
    wraps = program[:program.rindex("return x + 1")].count("\n") + 1
    return {"program": program, "impossible": impossible, "wraps": wraps, "where": where, "functions": taken,
            "translated": translated, "with_contract": carried}


class Hint(Exception):
    """The contract can be stated, but the function cannot be given to Gobra; the text says why."""


class Gobra(backends.Backend):
    name, langs, method, adapter = "gobra", ("go",), backends.DEDUCTIVE, True
    trust = ("Gobra's translation of Go to Viper with its overflow check, the Silicon verifier and Z3, accepted without a "
             "proof certificate; int and uint taken as 64 bits wide; the contract as translated by AnyProof to Gobra "
             "conditions over unbounded integers; the function and the functions of the file it calls are verified "
             "in a generated file, their code copied unchanged")
    install = ("gobra.jar and z3 from the project's own container image ghcr.io/viperproject/gobra (its GitHub releases "
               "carry no files), under $ANYPROOF_TOOLS/gobra with a `gobra` launcher linked into $ANYPROOF_TOOLS/bin; "
               "needs Java 11 or later, and Go")

    def tool(self):
        return backends.find_tool("gobra")

    def environment(self, work=None):
        env = dict(os.environ)
        for k in ("JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS", "JDK_JAVA_OPTIONS"):
            env.pop(k, None)
        java = backends.find_tool("java")
        if java:
            env["PATH"] = os.pathsep.join([os.path.dirname(java), env.get("PATH", "")])
        env["GOBRA_JAVA_OPTS"] = "-XX:ActiveProcessorCount=2 -XX:TieredStopAtLevel=1 -XX:+UseSerialGC" + (" -Duser.home=%s -Djava.io.tmpdir=%s" % (work, work) if work else "")
        return env

    def detect(self):
        exe = self.tool()
        if not exe or not backends.find_tool("java") or not backends.find_tool("go"):
            return None
        try:
            r = procs.call([exe, "--version"], capture_output=True, text=True, timeout=60, env=self.environment(),
                               stdin=subprocess.DEVNULL)
        except (OSError, subprocess.TimeoutExpired):
            return None
        if "Gobra" not in r.stdout + r.stderr:
            return None
        # the jar calls itself 0.1.0-SNAPSHOT; the launcher prints the release it was installed from
        m = re.search(r"^release (\S+)", r.stdout, re.M) or re.search(r"version (\S+)", r.stdout + r.stderr)
        return "Gobra %s" % m.group(1) if m else "Gobra"

    def command(self, exe, limit):
        return [exe, "--overflow", "--backend", "SILICON", "--packageTimeout", "%ds" % limit, "-i", "unit.go"]

    def check(self, text, lang, func, spec, options):
        try:
            made = generate(text, func, spec)
        except Hint as e:
            return {"status": "inconclusive", "reason": "not given to Gobra: %s" % e}
        except No:
            return None                      # never check a different claim from the one written
        except (OSError, subprocess.TimeoutExpired, ValueError) as e:
            return {"status": "inconclusive", "reason": "the file could not be prepared for Gobra: %s" % str(e)[:200]}
        except RecursionError:
            return None
        limit = int(options.get("timeout") or SECONDS)
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            with open(os.path.join(d, "unit.go"), "w", encoding="utf-8") as fh:
                fh.write(made["program"])
            try:
                p = procs.Popen(self.command(self.tool(), limit), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     text=True, errors="replace", cwd=d, env=self.environment(d), stdin=subprocess.DEVNULL,
                                     start_new_session=True)
            except OSError as e:
                return {"status": "inconclusive", "reason": "Gobra could not run: %s" % e}
            try:
                out, _ = p.communicate(timeout=limit + 20)
            except subprocess.TimeoutExpired:
                out = None
            finally:
                try:
                    os.killpg(p.pid, signal.SIGKILL)     # Gobra's own Z3 processes
                except OSError:
                    pass
                p.communicate()
        if out is None:
            return {"status": "inconclusive", "reason": "Gobra timed out after %d seconds" % limit,
                    "translated_contract": made["translated"]}
        return self.judge(made, p.returncode, out, func, spec or {})

    @staticmethod
    def errors(out):
        """[(line, message, detail)] of Gobra's answer."""
        return [(int(m.group(1)), m.group(2).strip(), m.group(3).strip()) for m in re.finditer(
            r"Error at: <unit\.go:(\d+):\d+> ([^\n]*)\n?([^\n]*)", out)]

    def judge(self, made, code, out, func, spec):
        def undecided(reason):
            return {"status": "inconclusive", "reason": reason, "translated_contract": made["translated"]}
        total = re.search(r"Gobra found (\d+) errors?\.", out)
        found = self.errors(out)
        if "xception" in out or "timed out" in out.lower() or "timeout" in out.lower() or not total or code != 1:
            rows = [x for x in out.split("\n") if "xception" in x or "ERROR" in x or "imeout" in x]
            return undecided("Gobra gave no complete answer: %s" % (rows[0].split(" - ")[-1][:200] if rows else "exit %s" % code))
        if int(total.group(1)) != len(found):
            return undecided("Gobra's error count does not match the errors it printed")
        false_ok = [e for e in found if e[0] == made["impossible"] or (
            made["where"].get(e[0]) == "apImpossible" and "Assertion false might not hold" in e[2])]
        wraps = [e for e in found if e[0] == made["wraps"] and "overflow" in e[1]]
        ours = [e for e in found if e not in false_ok and e not in wraps]
        mine = [e for e in ours if made["where"].get(e[0]) != "apImpossible"]
        if mine or ours:
            said = []
            for line, what, detail in mine or ours:
                name = made["where"].get(line)
                s = "%s%s%s" % (what, " " + detail.rstrip(".") if detail else "", " (in %s, which it calls)" % name if name not in (func, "apImpossible", None) else "")
                if s not in said:
                    said.append(s)
            return undecided("Gobra did not prove the function: %s. Gobra gives no counterexample; the function may be "
                             "correct and need a `// invariant:` or `// decreases:` comment above a loop, or a contract on a "
                             "function it calls" % "; ".join(said)[:500])
        if len(wraps) != 1:
            return undecided("Gobra accepted x + 1 without a bound on x, so its overflow check was not in force")
        if len(false_ok) != 1:
            return undecided("Gobra also proves the impossible clause `false` for this function: no input meets its "
                             "requires clauses, so the proof says nothing about the code")
        others = [n for n in made["functions"] if n != func]
        claim = "for every input%s the function returns%s, with no integer overflow, division by zero, index out of range or panic" % (
            " that meets the requires clauses" if spec.get("requires") else "",
            " and every ensures clause holds" if spec.get("ensures") else "")
        return {"status": "tool_proved", "terminates": True, "translated_contract": made["translated"], "claim": claim,
                "reason": "Gobra verified the function with its overflow check on, termination included: %s%s. In the same "
                          "run it refused the clause `false` for this function and an unbounded x + 1, as it must" % (
                              claim, "; the functions of the file it calls (%s) were verified in the same run" %
                              ", ".join(sorted(others)) if others else "")}


BACKEND = Gobra()
