"""Discover project conventions. Never load or execute project configuration."""

import shutil

from . import native, planner, recipes

PROFILES = {
    ".py": (
        ["crosshair", "pytest", "mypy"],
        ["pyproject.toml", "pytest.ini", "tox.ini"],
    ),
    ".c": (
        ["frama-c", "cbmc", "clang", "gcc"],
        ["Makefile", "CMakeLists.txt", "compile_commands.json"],
    ),
    ".h": (
        ["frama-c", "cbmc", "clang"],
        ["Makefile", "CMakeLists.txt", "compile_commands.json"],
    ),
    ".cpp": (
        ["cbmc", "clang++", "g++"],
        ["Makefile", "CMakeLists.txt", "compile_commands.json"],
    ),
    ".java": (
        ["openjml", "mvn", "gradle", "javac"],
        ["pom.xml", "build.gradle", "build.gradle.kts"],
    ),
    ".rs": (["verus", "cargo-kani", "cargo"], ["Cargo.toml"]),
    ".go": (["go", "gobra"], ["go.mod"]),
    ".ts": (["tsc", "node", "npm"], ["package.json", "tsconfig.json"]),
    ".js": (["node", "npm"], ["package.json"]),
    ".dfy": (["dafny"], []),
    ".lean": (["lake", "lean"], ["lakefile.lean", "lakefile.toml"]),
    ".cs": (["dotnet"], []),
}


def discover(db, path):
    name = db.relative(path)
    file = db.root / name
    if not file.is_file():
        raise ValueError("missing source")
    ext = file.suffix
    commands, markers = PROFILES.get(ext, ([], []))
    markers = markers + [
        "AGENTS.md",
        "CLAUDE.md",
        "Makefile",
        "justfile",
        "CONTRIBUTING.md",
    ]
    dirs = [file.parent]
    while dirs[-1] != db.root:
        dirs.append(dirs[-1].parent)
    signals = []
    for directory in dirs:
        for marker in dict.fromkeys(markers):
            p = directory / marker
            if not p.is_symlink() and p.is_file():
                signals.append(str(p.relative_to(db.root)))
    tools = {
        c: bool(native.find(c) if c in native.TOOLS else shutil.which(c))
        for c in commands
    }
    declared = list(recipes.catalog(db, name))
    for r in declared:
        cmd = r["argv"][0]
        tools[cmd] = bool(recipes.executable(cmd))
    return dict(
        path=name,
        recipes=[
            dict(
                tool=r["id"],
                symbol=r["symbol"],
                claim=r["claim"],
                kind=r["kind"],
                argv=r["argv"],
            )
            for r in declared
        ],
        recipe_template=recipes.template(name, "", ""),
        extension=ext,
        project_files=signals,
        commands_detected=tools,
        z3_adapter=ext in db.backends,
        automatic_harness=any(a.supports(name) for a in planner.ADAPTERS),
        guidance="Inspect existing specifications, build files and tests. Prefer a semantic verifier that covers the requested claim. For uncovered code write an isolated native harness and a project recipe. Replan before executing through the CLI. Record test results separately.",
    )
