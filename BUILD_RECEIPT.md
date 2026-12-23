# Standalone build receipt (private release staging)

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, bubblewrap 0.9.0. The exact repaired Lean source snapshot was checked at commit `9df291306e058027332ac5087607d1b81a07d5ce`. Its original 72-entry manifest SHA-256 was `88dc307e1e7e0e883f2cb1761a370b64b82797f314b52d7a9ca7f272f40e89fa`.

The old 0f8b7313 candidate compiled but the protected Comparator rejected a module-dependent helper constant in FixedRate. The repair placed the same 36 definitions in a shared module; Challenge, Solution, Verify, comparator.json and all theorem statements/proof bodies were unchanged. The new clean project build completed 5,702 jobs, exit 0, with cached pinned Mathlib. At 2026-12-23 03:23:40 UTC the protected Comparator accepted both headline endpoints with the default Lean kernel, exit 0. The network-isolation probe succeeded. The independent cold project build reproduced 5,702 jobs at exit 0, with only propext, Classical.choice and Quot.sound in the axiom reports.

This is a source-bound verification receipt for the earlier tested snapshot, not a claim that this metadata refresh was replayed or accepted by the registry. The proof sources and Comparator config are byte-identical here; metadata and checksums are updated. Direct independent con-ron and NanoDa proof replays both succeeded on the exact full Comparator export (built-in and primitive targets included). See INDEPENDENT_REPLAY.md. The registry’s protected run remains pending. No Palomar mechanical or publication status is claimed.

No sandbox bypass was used; the separate direct checks do not replace the registry’s own protected verification.
