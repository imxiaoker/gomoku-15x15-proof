# Rust checker

A checker for GKPC v1.1 certificates written in Rust, using only the standard library (including its own SHA-256). It was written from the rules document and the certificate specification in the repository's `docs/` folder, without reference to the C and Python checkers.

From this folder:

```bash
cargo build --release --offline --locked
target/release/gkpc-check3 CERTIFICATE.gkpc
```

Output and exit status follow section 7 of the specification: seven lines on standard output for an accepted certificate, exit status 0 (accepted), 1 (rejected) or 2 (cannot read the file).

`vectors/` holds 114 small certificates written for this checker, and `vectors/predictions.json` the outcome predicted for each one (`["ACCEPT", bound]` or `["REJECT", error-code]`) with the reason. `vectors/make.rs` is the stand-alone program that wrote them.
