# Independent proof replay (2026-12-23 UTC)

TESTED — source identity: private JLM proof commit 9df291306e058027332ac5087607d1b81a07d5ce. Original 72-file source manifest 88dc307e1e7e0e883f2cb1761a370b64b82797f314b52d7a9ca7f272f40e89fa verified. Metadata refresh does not modify any Lean sources, configuration or dependency pins.

- Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, prebuilt pinned dependency objects; clean project-local build: 5,702 jobs, exit 0. No warnings/errors. Exact standard axioms only for both headline and Verify declarations.
- Prior independently sandboxed default Lean kernel Comparator: PASS, exit 0 at 03:23:40 UTC on exact repaired source (both advertised endpoints).
- Direct bundled con-ron --verified --jobs=2 on full Comparator solution export: exit 0, accepted 33,753 declarations, 32,979 scheduled checks all complete (108.392 seconds). Full export size 220,012,594 bytes, 4,096,221 lines, SHA-256 20b8eb4a99802e9a6344d7534de7cdf4faaf4302466901a5addc9470f574a050. Both advertised endpoint names present; exactly propext, Quot.sound and Classical.choice are the axiom records.
- Direct NanoDa using the same full solution export, standard allowed axioms, Nat/String extensions, four threads: exit 0. Empty stdout/stderr, as observed.
- con-ron known-good control: exit 0, accepted three declarations. Deliberately ill-typed export changing a proof of True to a proof of False without changing True.intro: exit 1, rejected type mismatch in replayControl. 
- Official PalomarSubmission metadata contract load succeeded for the final updated metadata after the receipt-only wording edits. Negative controls on absent authors, invalid arXiv category, and inconsistent original-proof provenance all rejected.
- Actual host's network namespace setup does not support Bubblewrap. Direct independent checker commands were run as supplemental proof replay, not a substitute for a protected Palomar mechanical run. No registry verification or public release is claimed.

## Tool and log SHA-256

- build.log: 4004ed5a427e9d0db28abd43c00a71a5b13b6c0f169cda82e23fd0c23cc15b38
- conron-exact.log: 93b782af0023fcdfc15403dd68ae8a14857d44c82052ac4462d996f51ca9cc17
- nanoda-exact.log: e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855
- control/positive.ndjson: 5a088c91ef339925ce4bf8e641ec610036d99e5b50bbd634b978e8d2ae46dbdc
- control/negative.ndjson: 8d1656a3c4601f36410ad11c5028de9585e65b5c59d9a5156b22c0c95f843838

- lean: db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00
- leanexport: 8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5
- con-ron: 4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef
- nanoda_bin: 8241c5e6baa29490aa118d382f97961b208ae730fdb96545c2abed74c9ece5a8

## Exact target replay

From this pinned standalone package after a clean project build:
```bash
lake --wfail build
lake env leanexport Solution -- Quot Quot.mk Quot.lift Quot.ind ClockworkHeadline.physical_record ClockworkHeadline.sharp_clocked_memory propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam > solution.ndjson
con-ron --verified --jobs=2 --progress=1000 solution.ndjson
```
Use the bundled nanoda_bin on a configuration with export_file_path pointing to solution.ndjson, use_stdin=false, permitted_axioms=[propext, Quot.sound, Classical.choice], unpermitted_axiom_hard_error=false, num_threads=4, nat_extension=true, string_extension=true. For the full protected confirmation use the official template script on a compatible Linux host, then the separate Palomar verification service after owner authorization.
