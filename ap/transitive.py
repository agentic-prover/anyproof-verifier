"""Resolve bounded, statically named Python calls in the declaring module."""
import ast

from .core import python_source, require


def discover(root, entry, raw, expected):
    """Only follow imports named by current source. Never open a receipt-supplied path."""
    from . import finite_certificate as finite
    require(entry in expected and 1 < len(expected) <= 8, "Invalid imported source inventory.")
    found = {entry: raw}
    pending = [entry]
    while pending and set(found) != set(expected):
        path = pending.pop()
        tree = ast.parse(python_source(found[path]))
        for node in tree.body:
            if not isinstance(node, ast.ImportFrom) or not node.module or node.module == "__future__":
                continue
            dep = finite.resolve_import(path, node)
            if dep in found or dep not in expected:
                continue
            pair = dict(finite.read_sources(root, [entry, dep]))
            require(pair[entry] == raw, "Caller changed while reading imported helpers.")
            found[dep] = pair[dep]
            pending.append(dep)
    require(set(found) == set(expected), "Imported helper paths changed. Refresh the contract.")
    return found


def bind(entry, sources, root_scope, definitions_only):
    """Share a name slot only if every use resolves to the same physical function."""
    from . import kernel
    from .affine_certificate import checked_compilation
    scopes = {entry: root_scope}
    compiled = {}
    links = {}
    active = set()
    followed = set()

    def visit(local, path, remote, parents):
        key = (path, remote)
        require(key not in active and len(active) < 8, "Recursive or deep imported helper.")
        require(path in sources and path != entry and path not in parents,
                "Missing or cyclic imported source.")
        require(local not in root_scope[1], "An imported target collides with a caller definition.")
        if local in links:
            require(links[local][:2] == key, "Different modules bind the same helper name.")
            return
        require(len(links) < 24, "Too many imported helpers.")
        if path not in compiled:
            compiled[path] = checked_compilation(sources[path], "<imported helper>")
        tree, module = compiled[path]
        if definitions_only and path not in scopes:
            fn, target = kernel.selected_definition(tree, module, remote)
            if not target.co_names and not any(isinstance(n, ast.Call) for n in ast.walk(fn)):
                links[local] = (path, remote, fn, target)
                return
        if path not in scopes:
            try:
                scopes[path] = kernel.static_scope(tree, module, path)
            except ValueError as exc:
                raise ValueError(f"Cannot establish static bindings in {path}. {exc}") from exc
        imports, functions, codes = scopes[path]
        require(remote in functions, "Missing imported helper definition.")
        fn, target = functions[remote], codes[remote]
        kernel.signature(fn)
        calls = [node for node in ast.walk(fn) if isinstance(node, ast.Call)]
        require(all(isinstance(node.func, ast.Name) for node in calls)
                and {node.func.id for node in calls} == set(target.co_names),
                "Imported helper calls disagree with compiled globals.")
        active.add(key)
        links[local] = (path, remote, fn, target)
        for name in target.co_names:
            if name in imports:
                dep, symbol = imports[name]
                require(dep != path, "Self-import in helper.")
                followed.add((path, name))
                visit(name, dep, symbol, parents | {path})
            else:
                require(name in functions, "Unbound global in imported helper.")
                visit(name, path, name, parents)
        active.remove(key)

    imports, functions, codes = root_scope
    for local, (path, remote) in imports.items():
        followed.add((entry, local))
        visit(local, path, remote, set())

    # Even an unused import executes at module initialization. Check the
    # complete routing graph separately from the memoized function graph.
    checked = set()

    def check_routes(path, ancestors):
        require(path not in ancestors, "Cyclic module imports.")
        if path in checked or path not in scopes:
            return
        for name, (dep, _) in scopes[path][0].items():
            require((path, name) in followed, "Unchecked import in helper module.")
            check_routes(dep, ancestors | {path})
        checked.add(path)

    check_routes(entry, set())
    # A nested helper must never make a missing global in the entry resolve.
    hidden = links.keys() - imports.keys()
    require(not any(hidden.intersection(code.co_names) for code in codes.values()),
            "A caller references a helper outside its own module scope.")
    require({entry} | set(compiled) == set(sources), "Unexpected or unreachable imported source.")
    return links
