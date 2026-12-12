# Test corpus

`corpus/cases/` holds 1,051 generated certificates and `corpus/real/` 250 certificates from real search runs; `corpus/cases.jsonl` and `corpus/real.jsonl` give, for each file, the expected exit status and standard output. All three checkers produce these outputs. The names in the two lists are labels that record where each file came from; they do not describe the outcome, which is the expected exit status and output.

From the top of the repository, after building a checker as in step 1 of [VERIFY.md](../VERIFY.md):

```bash
python3 tests/compare.py --set all --jobs 4 -- ./gkpc_check
```

This runs the given checker command on every file and compares as section 7.3 of the certificate specification requires: the exit status always; for an accepted file all seven output lines byte for byte; for a rejected file the first two lines and the error code at the start of line 3 (the explanation after it may differ between checkers). It exits with status 0 when every case matches.

The harness contains no checking logic. Agreement on the corpus is evidence that a checker follows the specification, not a proof that it is correct.

## Six broken checkers

`tests/broken_checkers.py` makes six deliberately broken copies of the Python checker, each a plausible misreading of the rules or of the specification (for example, leaving the final five points out of the relevant set of a null line, or comparing budgets as unsigned numbers), and runs each on the generated cases:

```bash
python3 tests/broken_checkers.py --jobs 4
```

It lists the cases that catch each copy and exits with status 0 only if every copy disagrees with the expected output on at least one case. This takes a few minutes. It shows that the corpus detects these six errors; it says nothing about errors not on the list.
