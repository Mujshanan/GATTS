# CMI T2 dependency expansion — covariance, mean stages, and alias refresh

Status: **second-level source dependencies reproduced at the pinned upstream revision; full transitive closure remains open.**

- Upstream repository: `openai/NavierStokesAndEuler`
- Upstream commit: `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`
- GATTS audit branch: `cmi/migrate-source-trace-and-progress`
- Scope: the C-side `CorrectionAnalyticStep.step` dependency spine, specifically covariance assembly, signed covariance, temporal/rank reconstruction, and axisymmetric alias refresh.

This document records exact source declarations and their explicit premises. It is not a Lean proof that the listed declarations form the complete transitive dependency graph.

## 1. Frozen source artifacts

The following blob identifiers were fetched from the pinned upstream commit during this audit:

| File | Blob SHA | Relevant declaration |
|---|---|---|
| `NavierStokes/CorrectionStep.lean` | `34d00e34b2819f1b7c3b04bf4cb77ff98f96a9a3` | `assembledCovarianceIncrement_mem` (line 7491); `fourStage_mean_gain` (line 8471) |
| `NavierStokes/LabelSumBounds.lean` | `3e0b68b2448e747e24a5dcdb841ada543e6a8a41` | `uniform_coefficients_of_nonzero` (1036); `harmonic_covariance_increment_sum_mem` (1064) |
| `NavierStokes/SignedMeanGain.lean` | `1b09bf2f518787198055a67994ddf479209d98fc` | `remainderTensor_mem` (426); `incrementTensor_mem` (434); `signed_tensor_bounds` (462) |
| `NavierStokes/MeanStageRegularity.lean` | `70f509a6d19b6a833facb55a198742c9e3cb7fab` | `temporalStage_primitive` (130); `debt_smooth` (166); `rankGeometry_for_state` (186); `rankStage_primitive` (256) |
| `NavierStokes/ActualCycleExcluded.lean` | `5d37cee441c3349bc60bfc6d6b3e907b2a647c4f` | `stage_primitives` (71); `nextAxisymmetricAlias_all_powers` (156) |
| `NavierStokes/GaugeExcludedBounds.lean` | `1be595feabf5f96ecf45ec9babd0f18a84097be8` | `pressureAliasState_mean_bounds` (173); `temporalAliasState_mean_bounds` (214) |

These SHAs identify the fetched source blobs; the upstream commit remains the repository-level pin.

## 2. Particular covariance increment

The actual correction caller invokes `assembledCovarianceIncrement_mem` in `CorrectionStep.lean`. Its input contract is explicit:

- finite label sets, injective label maps, and a positive label-level condition;
- continuous localization windows on the strip domain;
- band-limited old and updated harmonic blocks;
- same-carrier identities between old and updated blocks;
- uniform velocity interaction bounds for both block families;
- zero-mode exclusions and nonzero angular frequencies;
- nonnegative and bounded partition weights;
- supported-oscillation witnesses for both families;
- exact representation of the current oscillation as the finite labelled field sum.

The theorem then:
1. rewrites the current field using the supplied representation;
2. derives uniform coefficient controls with `uniform_coefficients_of_nonzero`;
3. calls `harmonic_covariance_increment_sum_mem`.

The latter expands the covariance difference into the two cross terms and the correction self-term. It uses the harmonic covariance-sum estimate for each, plus the exact bilinear covariance increment identity. The self-term is weakened to the requested exponent using the explicit exponent inequality.

**Dependency consequence:** the covariance node is not justified by the label count alone. Its genuine prerequisites include carrier matching, support, zero-mode/frequency, partition-weight, and uniform interaction hypotheses.

## 3. Signed covariance split

`SignedMeanGain.signed_tensor_bounds` returns two distinct bounds:

- increment tensor at exponent (1+\sigma-\kappa);
- remainder tensor at exponent (1+\sigma+17/100+\kappa).

Its proof is a conjunction of:
- `incrementTensor_mem`, which assembles tangent-plus-curl blocks and reuses the harmonic covariance increment estimate;
- `remainderTensor_mem`, which calls the signed family's `remainder_sum_mem` with label, support, and exponent hypotheses.

The increment and remainder must remain separate graph nodes: they have different exponent conclusions and different premise families. Treating them as one opaque “signed covariance passed” edge would erase a meaningful proof obligation.

## 4. Four-stage mean/debt composition

`CorrectionStep.fourStage_mean_gain` takes, among other inputs:

- incoming primitive data;
- operator and base bounds;
- cumulative bounds and a pressure reconstruction identity;
- angular/axial moment-zero conditions;
- incoming theta and axial residual classes and defect bounds;
- moving covariance-increment witnesses for both wave updates;
- a covariance-class estimate for the first update;
- signed-family moving increment and cross-tensor estimates;
- exact field representation and label-reindexing identities;
- normalized scale/index controls, temporal operator identity, and rank geometry.

The proof's first concrete closure calls `gaugeWaveStage_mean_from_covariance`, supplying incoming primitive mean/covariance regularity, the first moving covariance increment, operator/base/cumulative bounds, pressure reconstruction, and residual/debt classes.

It then constructs the after-particular primitive state using `H.waveStage`, derives the second moving covariance input from the signed representation, and builds local data for the second wave update. The remainder of the theorem composes the signed update with temporal and rank stages and returns the temporal/rank increments, pressure increment, cumulative/debt bounds, theta residual, and axial residual after temporal-alias subtraction.

**Dependency consequence:** the wave-stage result depends on concrete primitive, covariance, operator, base, pressure, cumulative, and residual inputs. The theorem does not assume the desired post-stage estimates as a free conclusion.

## 5. Temporal and rank primitive reconstruction

The pinned `MeanStageRegularity.lean` source gives the following exact chain:

1. `temporalStage_primitive` obtains the temporal increment through `temporalIncrement_moving`, updates the mean, and preserves covariance via `GaugeDebtIncrement.temporalStage_covariance`.
2. `debt_smooth` derives smoothness of the three measured debt components from the primitive source, angular flux, and axial flux fields.
3. `rankGeometry_for_state` reuses the state-independent geometric rank data but replaces its state-dependent debt smoothness field with the newly derived `debt_smooth`.
4. `rankStage_primitive` obtains the rank increment through `rankIncrement_moving` and preserves covariance through `LocalRankDefect.rankStage_covariance`.
5. `temporal_rank_preserves` composes temporal reconstruction and refreshed rank geometry.

**Dependency consequence:** rank geometry reuse is conditional. The debt smoothness field is rebuilt from the actual new primitive state; it is not silently copied from the old state.

## 6. Axisymmetric alias refresh

`ActualCycleExcluded.nextAxisymmetricAlias_all_powers` has a substantial explicit premise set:

- incoming primitive data;
- moving covariance increments for the particular and signed wave stages;
- rank geometry;
- operator and base bounds;
- incoming and next-state cumulative bounds;
- incoming covariance and both covariance-increment class bounds;
- an ordinary class bound for the after-signed axial residual;
- an all-powers bound for the old alias.

Inside the theorem, `stage_primitives` constructs after-particular and after-signed primitive states, then temporal and rank states. The theorem derives:
- temporal alias bounds using `temporalAliasState_mean_bounds` and the raw after-signed axial residual;
- new pressure alias bounds using `pressureAliasState_mean_bounds` at the after-rank state;
- old pressure alias bounds at the incoming state.

It then applies the exact alias identity and closes by addition/subtraction of the three alias contributions.

The pressure-alias estimate itself derives source regularity and the state pressure-gradient class from primitive data, operator/base bounds, cumulative bounds, and covariance bounds. The temporal-alias estimate derives axial reconstruction regularity from primitive data and the pressure reconstruction identity, then uses the raw axial residual class and temporal operator/scale identities.

**Dependency consequence:** alias refresh is downstream of both covariance increments, primitive preservation, temporal/rank reconstruction, and two separate gauge-excluded estimate theorems. It is not a free “alias refresh” assumption.

## 7. Updated dependency frontier

| Subgraph | Source-observed result | Remaining work |
|---|---|---|
| Particular covariance | Caller contract and harmonic-sum reduction reproduced | Expand the internals of harmonic covariance summation and coefficient/support lemmas |
| Signed covariance | Increment/remainder split and their immediate callers reproduced | Expand `remainder_sum_mem` and the lower signed-family support/bound chain |
| First wave stage | Concrete premise contract and call reproduced | Expand gauge debt reconstruction and pressure/residual estimate internals |
| Second wave stage | Primitive transition and signed moving covariance input reproduced | Expand local-data and moving-field prerequisites |
| Temporal stage | Primitive update and covariance preservation reproduced | Expand `temporalIncrement_moving` and temporal alias decay |
| Rank stage | Debt refresh and primitive update reproduced | Expand `rankIncrement_moving`, rank desired support, and normalized parameter bounds |
| Alias refresh | Exact premises and three alias-estimate consumers reproduced | Expand `GaugeAliasDecay` and its radial moment estimates |
| Final block | Algebraic role identified in the existing source audit | Verify all four upstream coefficient-class witnesses and their construction |

## 8. What this does and does not establish

Established at the source-observation level:
- named declarations exist at the pinned revision;
- their immediate hypotheses and theorem applications have been inspected;
- the dependency spine is materially more detailed than the original high-level operation list.

Not established:
- complete transitive premise closure for any of the listed theorem bodies;
- a machine-extracted dependency graph from Lean elaboration;
- absence of hidden axioms, trust-boundary problems, or generated/implicit dependencies across the full source;
- completeness of the C endpoint graph;
- correspondence of the formal C proposition to an external target proposition;
- any CMI endpoint certificate.

The next highest-value task is to expand the lower-level contracts of `harmonic_covariance_increment_sum_mem`, `remainder_sum_mem`, `gaugeWaveStage_mean_from_covariance`, `temporalIncrement_moving`, `rankIncrement_moving`, and the `GaugeAliasDecay` estimates. In parallel, the extracted elaborated dependency graph must be compared against the source-observed ledger.

**Disposition remains: ABSTAIN.**


## 9. Third-level covariance expansion: slot disjointness and fixed overlap

A further pass over the same pinned `LabelSumBounds.lean` blob (SHA `3e0b68b2448e747e24a5dcdb841ada543e6a8a41`) inspected the declarations at lines 372, 466, 513, 523, 563, 599, and 624.

### 9.1 Cross-label terms vanish geometrically

`SupportedOscillations` requires every nonzero value of a label's oscillation to lie simultaneously in:
- the closed localization window associated with that label; and
- the lifted support of its native slot.

`supported_cross_product_zero` combines those two support witnesses with the slot system's disjointness theorem. For distinct labels, a product of one component from each oscillation must be zero.

`supported_covariance_fieldSum_eq` then uses label injectivity to turn distinct labels into distinct slot labels. It proves that the covariance of the two finite field sums is exactly the sum of the same-label covariances. This is the formal point at which cross-label interactions are removed; it is not an assumption that the covariance sum is diagonal.

### 9.2 The finite sum does not pay for total label count

`window_sum_memClass` controls a finite label sum using the window geometry and a fixed overlap estimate. Its derivative bound carries the explicit factor **2250**, not the cardinality of the active label set. The proof uses:
- injective labels and positive label levels;
- continuity of the localization window;
- support of each summand inside its label's closed window;
- uniform derivative/majorant bounds for each summand.

Thus the sum remains controlled when the number of active labels varies, provided the fixed geometric overlap hypotheses hold.

### 9.3 Same-label harmonic covariance estimate

`uniform_mixedBlockCovariance` reduces the block covariance to a real angular product estimate. Its premises include:
- band limitation of the first block;
- matching frequency, phase, and angular frequency for the second block;
- uniform wave-class bounds for both velocity coefficient families;
- nonnegative and at-most-one partition weights;
- nonzero angular frequency.

The internal route passes through `uniform_realAngularProduct`, `uniform_angularProduct`, and the finite Fourier coefficient sum. The source comments explicitly note that angular integration is evaluated before slow derivatives, avoiding a phase-derivative or carrier-frequency loss in this estimate.

### 9.4 Reassembled covariance theorem

`harmonic_covariance_sum_mem` combines the same-label harmonic estimate with `supported_covariance_sum_mem`. The latter uses:
- `supported_covariance_fieldSum_eq` to establish diagonalization from disjoint supports;
- `covariance_window_support` to place each nonzero same-label covariance in its closed window;
- `window_sum_memClass` to sum the localized classes with the fixed overlap constant.

Finally, `harmonic_covariance_increment_sum_mem` applies this sum theorem to the old/correction cross term and correction self-term, uses covariance symmetry for the reverse cross term, and closes with the exact bilinear covariance increment identity.

### 9.5 Expanded covariance dependency chain

```text
native-slot support + closed-window support
                 |
                 v
       cross-label product = 0
                 |
                 v
 covariance(fieldSum, fieldSum)
       = sum same-label covariance
                 |
                 v
 same-label harmonic coefficient bound
                 |
                 v
 window-localized sum bound (factor 2250)
                 |
                 v
 harmonic_covariance_sum_mem
                 |
                 +---- old × correction
                 +---- correction × old
                 +---- correction × correction
                 |
                 v
 exact covariance increment identity
                 |
                 v
 harmonic_covariance_increment_sum_mem
                 |
                 v
 assembledCovarianceIncrement_mem
```

This expansion establishes a source-observed mathematical route for the covariance sum and its increment. It does **not** yet expand all supporting estimates inside the uniform Fourier coefficient bounds, slot-geometry construction, or the upstream native support witnesses. It also does not provide the elaborated dependency graph.

**Newly narrowed frontier:** the covariance sum's key structural argument is now traced through support-induced diagonalization and a fixed overlap estimate. Remaining covariance work is concentrated in the coefficient/support witness constructors and their lower-level regularity bounds.
