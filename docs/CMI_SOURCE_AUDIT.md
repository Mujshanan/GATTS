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
