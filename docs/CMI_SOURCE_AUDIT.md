# GATTS-CMI source correspondence audit

Status: **Source-level comparison reproduced for two sampled claims; mathematical repair and full-proof impact remain open.**

## Frozen source inputs

- Natural-language manuscript: OpenAI, *Finite Time Blowup for Navier–Stokes*, 166-page September 2026 PDF: https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf
- Manuscript locations: Lemma 8.6 / (8.19), printed pp. 95–96; §10.3, Lemma 10.5, (10.17)–(10.19), printed pp. 122–123.
- Formal source repository: https://github.com/openai/NavierStokesAndEuler
- Formal source revision: f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
- Correspondence critique: Bastounis, Circelli, Hansen, *Navier–Stokes lost in translation*, arXiv:2610.08144v1 (submitted 2026-10-06): https://arxiv.org/abs/2610.08144

The source revision is pinned so later repository changes cannot silently rewrite what was compared. This file records observations, not a proof that the full construction fails.

## Audit A — inverse estimate, Lemma 8.6 / equation (8.19)

### Manuscript statement

For smooth zero-Haar-mean data on the two-torus, the manuscript states
||N⁻¹F||_{Cᵧᵐ} ≤ Cₘ ||F||_{Cᵧᵐ⁺⁴}
for every integer m ≥ 0 (equation (8.19), printed p. 96).

### Pinned Lean declaration

At the pinned source revision, NavierStokes/SmoothFamilyTorusInverse.lean contains norm_derivativeWord_inverse_le. Its two input jet hypotheses use w.length + 5; its conclusion bounds the w-derivative of the inverse. The adjacent mixedJet_inverse_bound likewise assumes w.length + 5 input derivatives.

### Finding

The cited formal estimate, as stated at that revision, assumes one more input derivative than the manuscript estimate. This is a statement-correspondence discrepancy. It does not establish that the manuscript estimate is false, nor that no other formal theorem proves it. A separate derivation of the m+4 estimate, with all small-divisor and coefficient assumptions exposed, is required before repairing or rejecting the manuscript claim.

## Audit B — pressure flux, equation (10.19)

### Manuscript statement

The manuscript states, for almost every t in (0,T),
|∫ π w·∇χ_R| ≤ C_T R⁻¹[(B_R+1)B_R^(1/2) + R⁻³ᐟ⁴B_R^(3/4)]
(equation (10.19), printed p. 123). The surrounding argument uses the preceding pressure decomposition and bounds to absorb the flux in the difference-energy inequality.

### Pinned Lean declaration

At the pinned source revision, NavierStokes/R3/PressureFlux.lean contains exists_uniform_actual_pressure_flux_bound. Its conclusion is pointwise for every R ≥ 1 and every t in (0,T), but the displayed right-hand side involves both cutoffL6 and dissipationRoot, including the terms dissipationRoot/R and 1/R², as well as an R⁻⁷ᐟ⁴ cutoffL6^(3/4) term.

### Finding

The formal bound is not syntactically the manuscript's displayed (10.19): it has a different expression and includes a localized dissipation quantity. Pointwise-in-time control is stronger in time quantification than an almost-everywhere statement, but that fact alone does not compare the two right-hand sides. One must derive the manuscript bound from the Lean bound using the exact definitions and preceding estimates, or establish an independent derivation. Do not label this simply "weaker" without proving the inequality direction.

## Dependency-graph implications

The current benchmarkGraph is deliberately provisional. Its edges mean that the endpoint is treated as depending on this sampled claim for invalidation testing; they are not machine-extracted dependencies from the full manuscript or Lean proof.

The two sampled discrepancies are separate correspondence obligations. They must not be collapsed into one Boolean "proof valid" flag. For each one, the graph needs:
1. a manuscript claim node with a frozen page/equation locator;
2. a formal declaration node with repository revision and declaration locator;
3. an explicit correspondence proposition (equality, implication in a stated direction, or a documented non-equivalence);
4. proof/evidence for that correspondence proposition;
5. downstream consumers derived from the actual dependency source.

Until those edges and correspondence propositions are checked against the exact proof path, GATTS may report a provisional invalidation closure only. It must abstain from claiming maximal preservation or full endpoint invalidation.

## Reproduction checklist

- [ ] Re-fetch the manuscript PDF and verify equations (8.19) and (10.19) against the frozen revision.
- [ ] Re-fetch the two Lean files at the pinned commit and compile the exact declarations in their original project.
- [ ] Derive or refute the m+4 estimate independently, with the exact hypotheses.
- [ ] Derive the manuscript pressure-flux inequality from the pinned Lean bound and the manuscript's prior estimates, or document the missing implication.
- [ ] Trace every consumer from the two declarations to the final endpoint; do not infer graph edges from names.
- [ ] Encode the verified correspondence propositions and source hashes as proof-carrying dependency witnesses.
- [ ] Only then strengthen the finite-graph invalidation and selective-recovery theorems.

## Scope limitation

This audit concerns two sampled intermediate estimates only. It does not decide whether the announced Navier–Stokes theorem is true or false, whether the complete proof succeeds, or whether the two discrepancies affect the final conclusion.


## Follow-up audit clarification — 2026-12-19

This addendum preserves the original sampled-statement findings while recording later source-level consumer tracing from the retained source repository.

### Pressure flux: endpoint consumer clarified

The Lean pressure-flux theorem `NavierStokesR3.PressureFlux.exists_uniform_actual_pressure_flux_bound` is consumed directly by `WholeSpaceUniqueness.classical_uniqueness_on_Icc`, and its resulting envelope is passed to `WholeSpaceComparisonClosure.eq_of_pressure_flux_bound`. The closure is written to consume that Lean envelope, combining it with the localized Sobolev, energy, and other flux estimates. Therefore the RHS difference from manuscript equation (10.19) is a correspondence/documentation audit item, but is **not by itself a demonstrated missing implication in the formal C closure**. The pressure-recovery and commutator derivation still requires independent assumption-level review.

### Inverse estimate: shared machinery traced; endpoint attribution open

The `m+5` loss is consumed by the full-jet inverse estimate and downstream Fourier/gauge/mean regularity machinery. The source-level audit has not established a theorem-use path from the specific temporal-inverse consumer to the selected candidate assembly or either terminal C/D declaration. Module imports are not counted as dependency edges. The manuscript `m+4` claim therefore remains a genuine named-statement mismatch, with endpoint impact **unclassified**.

### Correction analytic step: expanded source-observed proof spine

The retained source branch `Mujshanan/NS-3D-Research@ gatts-cmi-foundation` records the constructor route through `ActualParticularCycleData.actual_data`, `ActualCyclePreservation.particularData`, `waveData_of_particular`, `stepData_of_waves`, `stepData_of_particular`, `stepResult_of_particular`, and `CorrectionAnalyticStep.step`. It identifies the eight major analytic-step operations and expands covariance assembly, signed covariance, wave-stage mean gain, cross-defect promotion, temporal/rank reconstruction, alias refresh, and final-block estimates. This is a source-observed multi-level DAG description, not an authenticated complete dependency graph.

### Migration gap and repair branch

The original source branch contains `GATTS/CMICSourceTrace.lean`, but the GATTS `main` branch did not contain or import that module. It has now been copied unchanged and imported on branch `cmi/migrate-source-trace-and-progress`. CI must compile the migrated module before this migration repair is considered verified. Its strings remain audit locators, not authenticated Lean proof terms.

### Current verdict

- Pressure-flux consumer: traced; RHS manuscript correspondence remains open, but no direct formal closure gap has been demonstrated.
- Inverse (m+4/m+5): statement mismatch reproduced; C/D endpoint impact open.
- Correction analytic step: multi-level source trace exists; transitive premise closure and elaborated dependency completeness remain open.
- C endpoint and D endpoint certificates: not instantiated.
- Overall CMI endpoint disposition: **ABSTAIN / not established here**.
