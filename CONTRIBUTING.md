# Contributing

AnyProof is under the [Apache License 2.0](LICENSE). Contributions are taken under its section 5. Submit only what you have the
right to contribute, and no customer data, credentials or proprietary code.

## Report a wrong result

A proof for a contract that does not hold is the most serious fault AnyProof can have. Send the source file with its contract, the
input that breaks it, the output of `sh ap.sh check FILE`, and the output of `sh ap.sh methods`.

## Change the code

    sh install.sh --quick
    PYTHONPATH=.:tests .venv/bin/python -m unittest tests.test_engine_universal

Tests of tools that are not installed are skipped. Say in the pull request which ones ran.

- A change to what a verdict means needs a test with a contract that holds and one that does not
- A new tool needs an input it accepts, one it refutes and one it cannot handle. A run that says nothing is never a pass
- Tests and bounded searches are never called proofs
