"""Offline installation checks. Never read, import or execute a user's project."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3

from . import kernel, verified
from .core import Project, require
from .frontends import adapters


def proof_health():
    """Require a good source proof and refusal of an incorrect neighboring claim."""
    with tempfile.TemporaryDirectory(prefix="anyproof-doctor-") as tmp:
        root = Path(tmp).resolve()
        version = subprocess.run([str(kernel.LEAN), "--version"], cwd=root,
                                 env={"HOME": tmp, "PATH": "/usr/bin:/bin", "LANG": "en_US.UTF-8"},
                                 stdin=subprocess.DEVNULL, capture_output=True, text=True,
                                 timeout=10, check=True).stdout.strip()
        require(version.startswith("Lean (version 4.24.0,"), "Expected Lean 4.24.0.")
        db = Project(root, adapters())
        (root / "box.c").write_text("int size(int n) { return n*4+8; }")
        args = db, "box.c", "size"
        rules = ["0 <= n <= 100"]
        good = verified.check(*args, "result == 4*n+8", rules)
        require(good.get("status") == "kernel_checked" and
                good.get("proof", {}).get("machine_theorem") == "machineContract",
                good.get("reason") or "Expected the signed 32-bit C proof.")
        wrong = verified.check(*args, "result == 4*n+9", rules)
        require(wrong.get("status") == "proof_withheld" and "model_witness" in wrong
                and "proof" not in wrong, "Incorrect example was not rejected with a witness.")
        return dict(status="passed", lean_version="4.24.0", example="bounded C integer arithmetic",
                    correct_claim=good["status"], theorem_sha256=good["proof"]["theorem_sha256"],
                    wrong_claim=wrong["status"], end_to_end="not established")


def doctor(proof=False, as_json=False):
    found = kernel.LEAN.is_file()
    result = dict(python=sys.version.split()[0], z3=z3.get_version_string(),
                  tools={name: shutil.which(name) for name in ("anyproof","codex","claude","node","ruby","git")},
                  lean=str(kernel.LEAN) if found else None, proof_check={"status": "not_run"})
    if proof and found:
        try:
            result["proof_check"] = proof_health()
        except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
            result["proof_check"] = dict(status="failed", reason=str(exc)[:240])
    elif not found:
        result["proof_check"] = dict(status="unavailable",
            reason="Kernel proofs withheld. Run sh setup.sh --lean-home /absolute/path/to/lean-4.24.0 in the installation folder.")
    check = result["proof_check"]
    if as_json:
        print(json.dumps(result, sort_keys=True))
    else:
        print("Python", result["python"], "· Z3", result["z3"])
        for key, path in result["tools"].items():
            print(key, path or "not on PATH")
        print("Lean", result["lean"] or "unavailable")
        if check["status"] == "passed":
            print("Lean 4.24.0 checked the bounded C example. The off-by-one claim was rejected.")
            print("This checks the installation only. Your project was not examined.")
        elif check["status"] == "not_run":
            print("Run anyproof doctor --proof to check the installation on a C example.")
        else:
            print(check["reason"])
    return 2 if proof and check["status"] != "passed" else 0
