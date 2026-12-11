# Test corpus

`corpus/cases/` holds 1,051 generated certificates and `corpus/real/` 250 certificates from real search runs; `corpus/cases.jsonl` and `corpus/real.jsonl` give, for each file, the expected exit status and standard output. All three checkers produce these outputs. The names in the two lists are labels that record where each file came from; they do not describe the outcome, which is the expected exit status and output.

From the top of the repository, after building a checker as in step 1 of [VERIFY.md](../VERIFY.md):

```bash
python3 tests/compare.py --set all --jobs 4 -- ./gkpc_check
```

This runs the given checker command on every file and compares as section 7.3 of the certificate specification requires: the exit status always; for an accepted file all seven output lines byte for byte; for a rejected file the first two lines and the error code at the start of line 3 (the explanation after it may differ between checkers). It exits with status 0 when every case matches.

The harness contains no checking logic. Agreement on the corpus is evidence that a checker follows the specification, not a proof that it is correct.
