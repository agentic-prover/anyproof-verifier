import argparse
import sys
from . import team, daily
from .frontends import adapters
from .core import Project

COMMANDS = ("review","prove","integrations","dashboard","rules","protect","verify","ci","setup","doctor")


def cli(argv):
    cmd = argv[0]
    parser = argparse.ArgumentParser(prog="anyproof "+cmd)
    if cmd=="doctor":
        parser.add_argument("--proof", action="store_true", help="Require a real proof check on an isolated C example.")
        parser.add_argument("--json", action="store_true", help="Print machine-readable installation status.")
    if cmd=="review":
        parser.description="Inspect changed code in this Git checkout without running project tests."
        parser.add_argument("--base", help="compare the working tree with the merge base of this revision and HEAD")
        parser.add_argument("--json", action="store_true")
        parser.add_argument("--verbose", "-v", action="store_true")
    if cmd=="prove":
        for key in ("file","symbol","claim"):
            parser.add_argument(key)
    if cmd=="integrations":
        parser.add_argument("action",choices=["list","validate","install"],nargs="?",default="list")
        parser.add_argument("file",nargs="?")
    if cmd=="dashboard":
        parser.add_argument("--output", help="new HTML snapshot path")
        parser.add_argument("--no-open",action="store_true")
    if cmd=="rules":
        parser.add_argument("action",choices=["list","validate","install","show"],nargs="?",default="list")
        parser.add_argument("value", nargs="?")
    if cmd=="setup":
        parser.add_argument("--allow-local-checks",action="store_true",
                            help="Approve local AnyProof inspection, contract writes and check generation. Excludes execution.")
    if cmd=="protect":
        for key in ("file","symbol","rule"):
            parser.add_argument(key)
    if cmd=="verify":
        parser.add_argument("--run",action="store_true",help="execute trusted source with native runtimes")
    if cmd=="ci":
        parser.add_argument("action", choices=["init"])
    args = parser.parse_args(argv[1:])
    if cmd=="review":
        from .review import run
        return run(args.base,args.json,args.verbose)
    if cmd=="setup":
        from .setup import setup
        return setup(args.allow_local_checks)
    if cmd=="doctor":
        from .diagnostics import doctor
        return doctor(args.proof, args.json)
    db=Project(".",adapters())
    if cmd=="prove":
        from .proof import prove
        return prove(db,args.file,args.symbol,args.claim)
    if cmd=="integrations":
        return team.integration(db,args.action,args.file)
    if cmd=="rules":
        return team.pack(db,args.action,args.value)
    if cmd=="protect":
        return team.protect(db,args.file,args.symbol,args.rule)
    if cmd=="verify":
        return team.verify(db,args.run)
    if cmd=="ci":
        return team.setup_ci(db)
    from .dashboard import render
    return render(db,args.output,args.no_open)
