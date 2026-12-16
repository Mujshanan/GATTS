import GATTS.ProofCarrying

namespace GATTS.CMI

/-- The two official Navier--Stokes breakdown alternatives targeted here. -/
inductive CMIAlternative where
  | wholeSpace
  | periodicTorus
  deriving DecidableEq, Repr

/--
An abstract model of the exact logical interface used by the two forced
Navier--Stokes alternatives. A concrete instance must set Space to
EuclideanSpace ℝ (Fin 3), Scalar to ℝ, and instantiate the conditions and
solution predicates from the pinned ComparatorDefinitions source.
-/
structure CMIProblemModel where
  Space : Type
  Scalar : Type
  positiveViscosity : Scalar → Prop
  InitialVelocityDecay : (Space → Space) → Prop
  ForceDecay : (Space → Scalar → Space) → Prop
  InitialVelocityPeriodic : (Space → Space) → Prop
  ForcePeriodic : (Space → Scalar → Space) → Prop
  GlobalSolutionRn :
    Scalar → (Space → Space) → (Space → Scalar → Space) →
      (Space → Scalar → Space) → (Space → Scalar → Scalar) → Prop
  GlobalSolutionPeriodic :
    Scalar → (Space → Space) → (Space → Scalar → Space) →
      (Space → Scalar → Space) → (Space → Scalar → Scalar) → Prop

/--
The two exact endpoint proposition shapes: for every positive viscosity,
there exist admissible initial data and forcing for which no global solution
in the corresponding solution class exists. The model supplies the analytic
definitions; the quantifiers and logical structure are fixed here.
-/
def CMIEndpointTarget (M : CMIProblemModel) :
    CMIAlternative → Prop
  | .wholeSpace =>
      ∀ nu, M.positiveViscosity nu →
        ∃ u₀ : M.Space → M.Space, ∃ f : M.Space → M.Scalar → M.Space,
          M.InitialVelocityDecay u₀ ∧ M.ForceDecay f ∧
          ¬ (∃ v : M.Space → M.Scalar → M.Space,
              ∃ p : M.Space → M.Scalar → M.Scalar,
                M.GlobalSolutionRn nu u₀ f v p)
  | .periodicTorus =>
      ∀ nu, M.positiveViscosity nu →
        ∃ u₀ : M.Space → M.Space, ∃ f : M.Space → M.Scalar → M.Space,
          M.InitialVelocityPeriodic u₀ ∧ M.ForcePeriodic f ∧
          ¬ (∃ v : M.Space → M.Scalar → M.Space,
              ∃ p : M.Space → M.Scalar → M.Scalar,
                M.GlobalSolutionPeriodic nu u₀ f v p)

/--
A CMI endpoint certificate is deliberately parameterized by the intended
mathematical target. The formal theorem must imply that target; a Lean theorem
about a merely similar proposition is not enough.

The source binding records provenance coordinates but does not authenticate
the source or prove that the locator identifies the stated proposition.
-/
structure CMIEndpointCertificate
    (Target : CMIAlternative → Prop)
    (alternative : CMIAlternative) where
  FormalStatement : Prop
  formalProof : FormalStatement
  formalImpliesTarget : FormalStatement → Target alternative
  formalSource : SourceBinding
  targetSource : SourceBinding

/-- A checked certificate establishes its selected official alternative. -/
theorem cmi_endpoint_certificate_sound
    {Target : CMIAlternative → Prop}
    {alternative : CMIAlternative}
    (certificate : CMIEndpointCertificate Target alternative) :
    Target alternative :=
  certificate.formalImpliesTarget certificate.formalProof

/--
A CMI resolution witness establishes at least one of the two alternatives.
This theorem is only as strong as the supplied Target predicate and endpoint
certificate; it does not define or prove the Navier--Stokes PDE statement.
-/
structure CMIResolutionWitness
    (Target : CMIAlternative → Prop) where
  alternative : CMIAlternative
  certificate : CMIEndpointCertificate Target alternative

theorem cmi_resolution_witness_establishes_alternative
    {Target : CMIAlternative → Prop}
    (witness : CMIResolutionWitness Target) :
    ∃ alternative, Target alternative := by
  exact ⟨witness.alternative,
    cmi_endpoint_certificate_sound witness.certificate⟩

/-- Audit outcomes prevent a sampled source discrepancy from being silently
promoted to a verified correspondence. -/
inductive CorrespondenceAuditStatus where
  | notAudited
  | provisional
  | verified
  | discrepancy
  | rejected
  deriving DecidableEq, Repr

/--
A source-audit record is metadata only. In particular, the verified label
must not be accepted as proof; only an actual Lean correspondence witness
such as CMIEndpointCertificate.formalImpliesTarget can establish a target.
-/
structure CMISourceAuditRecord where
  claimId : String
  manuscriptLocator : String
  formalDeclaration : String
  formalRevision : String
  status : CorrespondenceAuditStatus
  deriving Repr

/-- Current sampled discrepancies remain explicitly unverified. -/
def inverseEstimateAudit : CMISourceAuditRecord where
  claimId := "NS-inverse-estimate-m4"
  manuscriptLocator := "Lemma 8.6 / equation (8.19), printed pp. 95-96"
  formalDeclaration := "norm_derivativeWord_inverse_le"
  formalRevision := "f9e8bc5b38b6e212696e8a30e3e91517af887bbd"
  status := .discrepancy

def pressureFluxAudit : CMISourceAuditRecord where
  claimId := "NS-pressure-flux"
  manuscriptLocator := "equation (10.19), printed p. 123"
  formalDeclaration := "exists_uniform_actual_pressure_flux_bound"
  formalRevision := "f9e8bc5b38b6e212696e8a30e3e91517af887bbd"
  status := .discrepancy

example : inverseEstimateAudit.status = .discrepancy := rfl
example : pressureFluxAudit.status = .discrepancy := rfl


/--
An endpoint certificate specialized to the exact quantifier structure above.
The remaining work is to instantiate `M` with the pinned comparator definitions
and supply a kernel-checked formal proof plus the formal-to-target implication.
-/
abbrev CMIModelEndpointCertificate
    (M : CMIProblemModel) (alternative : CMIAlternative) :=
  CMIEndpointCertificate (CMIEndpointTarget M) alternative

/-- A model-specialized endpoint certificate establishes the corresponding
whole-space or periodic alternative with its full positive-viscosity quantifiers. -/
theorem cmi_model_endpoint_certificate_sound
    {M : CMIProblemModel} {alternative : CMIAlternative}
    (certificate : CMIModelEndpointCertificate M alternative) :
    CMIEndpointTarget M alternative :=
  cmi_endpoint_certificate_sound certificate

end GATTS.CMI
