"""Solver checks for small numeric JavaScript and TypeScript functions."""
import re
from pathlib import Path

import z3

from . import contracts, automatic
from .core import require, digest
from .integers import formula, OPS

LIMIT = 2**53-1
MODEL = "primitive JS safe integers, numeric equality, standard Math.min/max"
ID = r"[A-Za-z_][A-Za-z_0-9]*"
RESERVED = set("arguments eval Math function return yield let await break case catch class const continue debugger default delete do else enum export extends false finally for if implements import in instanceof interface new null package private protected public static super switch this throw true try typeof var void while with".split())


def analyze(source, suffix, symbol, claim):
    require(len(source)<=8192 and source.isascii() and suffix in (".ts",".mts",".js",".mjs"),
            "expected one small JS or TS module")
    # No comments, imports, implicit semicolon after return, casts or arbitrary calls.
    match = re.fullmatch(r"\s*export\s+function\s+("+ID+r")\s*\(([^()]*)\)\s*(:\s*number\s*)?"
                         r"\{\s*return[ \t]+([^;{}\r\n]+);?\s*\}\s*",source)
    require(match and match[1]==symbol and symbol not in RESERVED, "unsupported function declaration")
    ts = suffix in (".ts",".mts")
    require(ts or not match[3],"TypeScript annotation in JS")
    names=[]
    for param in match[2].split(","):
        m = re.fullmatch(r"\s*("+ID+r")\s*(:\s*number)?\s*",param)
        require(m and (ts or not m[2]) and m[1] not in RESERVED,"unsupported parameter")
        names.append(m[1])
    require(1<=len(names)<=3 and len(set(names))==len(names),"expected 1 to 3 distinct parameters")
    env = {name:z3.Int("arg"+str(i)) for i,name in enumerate(names)}
    def term(text):
        text=text.strip()
        if text in env:
            return env[text]
        require(re.fullmatch(r"-?(0|[1-9][0-9]{0,15})",text) and abs(int(text))<=LIMIT,"unsupported term")
        return z3.IntVal(int(text))
    expr=match[4].strip()
    ternary=re.fullmatch(r"([\w-]+)\s*(<=|>=|<|>)\s*([\w-]+)\s*\?\s*([\w-]+)\s*:\s*([\w-]+)",expr)
    if ternary:
        a,op,b,x,y=ternary.groups()
        result=z3.If(OPS[op](term(a),term(b)),term(x),term(y))
    else:
        tokens=re.compile(r"\s*(Math\.(?:min|max)\(|[(),]|-?[a-zA-Z_0-9]+)")
        pos=0
        def pop():
            nonlocal pos
            m=tokens.match(expr,pos)
            require(m,"unsupported numeric expression")
            pos=m.end()
            return m[1]
        def parse(depth):
            require(depth<=8,"expression too deep")
            token=pop()
            if token not in ("Math.min(","Math.max("):
                return term(token)
            left=parse(depth+1)
            require(pop()==",","expected two arguments")
            right=parse(depth+1)
            require(pop()==")","expected closing parenthesis")
            return z3.If(left<=right if token=="Math.min(" else left>=right,left,right)
        result=parse(0)
        require(pos==len(expr),"trailing expression")
    solver=z3.Solver()
    solver.set(timeout=1500)
    for x in env.values():
        solver.add(x>=-LIMIT,x<=LIMIT)
    solver.add(z3.Not(formula(claim,list(env.values()),result)))
    answer=solver.check()
    if answer==z3.sat:
        model=solver.model()
        witness={k:model.eval(x,model_completion=True).as_long() for k,x in env.items()}
        return "refuted",f"{witness} gives {model.eval(result)}"
    return ("proved","") if answer==z3.unsat else ("unknown","solver inconclusive")


def prove(db, path, symbol, claim):
    name=db.relative(path)
    file=db.root/name
    require(file.is_file() and file.stat().st_size<=8192,"missing or oversized source")
    raw=file.read_bytes()
    status,note=analyze(raw.decode(),file.suffix,symbol,claim)
    c,_=contracts.refresh(db,name,write=False)
    require(c["sha256"]==digest(raw) and symbol in c["units"],"review source and symbol")
    unit=c["units"][symbol]
    cl=contracts.add(unit,"ensures",claim+" ("+MODEL+")","explicit numeric proof")
    unit.pop("waived",None)
    contracts.attach(unit,cl,status,"z3",note)
    cl["evidence"]["module_digest"]=digest(raw)
    # The entire accepted module consists of one return over primitive inputs.
    # Only discharge this precise effect clause under explicit numeric assumptions.
    requirements = {x["text"] for x in unit["clauses"] if x["kind"]=="requires"}
    params = re.search(r"function\s+\w+\s*\(([^)]*)",raw.decode())[1]
    names = [arg.split(":")[0].strip() for arg in params.split(",")]
    prefix = ", ".join(names) + (" is a number" if len(names)==1 else " are numbers")
    numeric = prefix+" (not NaN)" in requirements
    if numeric:
        for effect in unit["clauses"]:
            if effect["kind"]=="effects" and effect["text"]=="no state change or I/O" and not effect.get("evidence"):
                contracts.attach(unit,effect,"proved","restricted expression analysis",
                    "Single pure expression under primitive numeric inputs and unmodified standard Math intrinsics.")
                effect["evidence"]["module_digest"]=digest(raw)
    contracts.store(db,c)
    automatic.settle(db,name)
    print("model_proved" if status == "proved" else status,claim,MODEL,note)
    return {"proved":4,"refuted":3,"unknown":2}[status]
