import Std

namespace GATTS.CMI

/-- Typed identifiers for the first Navier--Stokes correspondence benchmark.
These names identify claims; they do not encode or prove the PDE estimates. -/
inductive Obligation where
  | officialStatement
  | inverseEstimatePaper_m4
  | inverseEstimateLean_m5
  | pressureFluxPaper
  | pressureFluxUpstreamLean
  | pressureFluxCompanionLean
  | finalCMIEndpoint
  deriving DecidableEq, Repr, Inhabited

/-- An edge (dependent, prerequisite) means the dependent uses the prerequisite. -/
abbrev DependencyGraph := List (Obligation × Obligation)

def dependsOn (G : DependencyGraph) (dependent prerequisite : Obligation) : Prop :=
  (dependent, prerequisite) ∈ G

/-- Least downstream invalidation closure. -/
inductive Affected (G : DependencyGraph) (roots : List Obligation) :
    Obligation → Prop where
  | root {o : Obligation} (h : o ∈ roots) : Affected G roots o
  | dependent {o prerequisite : Obligation}
      (hp : Affected G roots prerequisite)
      (he : dependsOn G o prerequisite) :
      Affected G roots o

theorem affected_root (G : DependencyGraph) (roots : List Obligation)
    (o : Obligation) (h : o ∈ roots) :
    Affected G roots o :=
  Affected.root h

theorem affected_dependent (G : DependencyGraph) (roots : List Obligation)
    {o prerequisite : Obligation}
    (hp : Affected G roots prerequisite)
    (he : dependsOn G o prerequisite) :
    Affected G roots o :=
  Affected.dependent hp he

inductive Disposition where
  | inherited
  | recertified
  | withdrawn
  | abstain
  deriving DecidableEq, Repr

/-- Conservative executable certificate-transfer policy. -/
def decideDisposition
    (oldTransferValid : Bool)
    (replacementEvidence : Option (Bool × Bool)) :
    Disposition :=
  if oldTransferValid then
    .inherited
  else
    match replacementEvidence with
    | some (true, true) => .recertified
    | some _ => .withdrawn
    | none => .abstain

#eval decideDisposition true none
#eval decideDisposition false (some (true, true))
#eval decideDisposition false (some (false, true))
#eval decideDisposition false none

/--
A certificate separates formal proof from semantic correspondence.
The formal theorem is not accepted as a certificate for the intended target
unless the correspondence proposition is also supplied.
-/
structure ObligationCertificate (Target : Obligation → Prop)
    (o : Obligation) where
  FormalStatement : Prop
  formalProof : FormalStatement
  correspondence : FormalStatement ↔ Target o
  DependenciesValid : Prop
  dependenciesProof : DependenciesValid

theorem certificate_proves_target
    {Target : Obligation → Prop} {o : Obligation}
    (c : ObligationCertificate Target o) : Target o :=
  c.correspondence.mp c.formalProof

/-- Every accepted obligation must carry a target-corresponding certificate. -/
theorem accepted_graph_sound
    (Target : Obligation → Prop)
    (accepted : List Obligation)
    (hasCertificate :
      ∀ o, o ∈ accepted → ObligationCertificate Target o) :
    ∀ o, o ∈ accepted → Target o := by
  intro o ho
  exact certificate_proves_target (hasCertificate o ho)

/-- If a node is accepted, each recorded prerequisite must also be accepted. -/
def DependencyClosed (G : DependencyGraph) (accepted : List Obligation) : Prop :=
  ∀ dependent prerequisite,
    dependent ∈ accepted →
    dependsOn G dependent prerequisite →
    prerequisite ∈ accepted

theorem accepted_prerequisites_are_accepted
    (G : DependencyGraph) (accepted : List Obligation)
    (hclosed : DependencyClosed G accepted)
    {dependent prerequisite : Obligation}
    (hdependent : dependent ∈ accepted)
    (hdep : dependsOn G dependent prerequisite) :
    prerequisite ∈ accepted :=
  hclosed dependent prerequisite hdependent hdep

/--
Selective recovery soundness. This is conditional on checked certificates for
all accepted nodes; the theorem does not construct those certificates.
-/
theorem selective_recovery_sound
    (Target : Obligation → Prop)
    (G : DependencyGraph)
    (accepted : List Obligation)
    (hasCertificate :
      ∀ o, o ∈ accepted → ObligationCertificate Target o)
    (_dependencyClosed : DependencyClosed G accepted) :
    ∀ o, o ∈ accepted → Target o :=
  accepted_graph_sound Target accepted hasCertificate

end GATTS.CMI
