# Every cut has rank three, but memory grows
**Author:** John Tripodo

The same fixed stationary qubit instrument has nonnegative rank exactly three at each internal chronological cut, but exact classical simulation with a free deterministic clock requires order \(N^{1/3}\) persistent labels. For each fixed \(0<\varepsilon<1\), the optimal width at whole-record total variation error at most \(\varepsilon\) has order \((\log(N+2))^{1/3}\).

## Lean statements

- `ClockworkHeadline.physical_record`: explicit two-Kraus symbol maps, normalized initial density, averaged stationarity, trace preservation, complete positivity for arbitrary finite ancillary systems, and the actual record trace formula.
- `ClockworkHeadline.sharp_clocked_memory : CutRankThree ∧ ExactRate ∧ FixedRate`: both ordinary and nonnegative rank three at each positive internal cut; matching upper/lower width inequalities for exact and fixed-error simulation, with no bound on the competitor beyond width and the stochastic laws. All 146 emitted symbols are observed; hidden-state labels are not. The competitor has no free external access to latent data.
- `ClockworkHeadline.ExactWidth` and `ApproxWidth` use literal stochastic kernels with arbitrary deterministic time dependence and all persistent labels in `Fin m`. The fixed instrument uses \(q=1/2\), \(\alpha=(\sqrt5-1)/2\). The general badly-approximable versions of the bounds are proved separately.

The central claims are LEAN_VERIFIED, module-isolated with only standard axioms. Ancillary results about homogeneous width are written only; these are not Comparator targets. A protected Comparator run on the repaired source completed with Lean’s default kernel accepting both advertised endpoints. A separate direct replay of the exact full Comparator export accepted both endpoints in the bundled con-ron (verified mode) and NanoDa checkers. The independent replay was not run inside Palomar’s protected verifier; no registry mechanical acceptance or registration is claimed.

## Build

Lean 4.36.0; Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

```sh
lake exe cache get
lake --wfail build
lake env lean --trust=0 -DwarningAsError=true Verify.lean
```

The only axioms used by the two headline declarations are `propext`, `Classical.choice`, and `Quot.sound`. The independent challenge states the literal definitions and exactly the two headline theorems. The challenge placeholders are not part of the solution library.

License: Apache-2.0. AI systems assisted mathematical development, formalization, exposition and independent computational checks.
