import GATTS.Benchmark

namespace GATTS.CMI

/--
A recovered certificate is sourced from the old certificate only when the
obligation is outside the invalidation closure. Obligations inside the closure
must carry a replacement certificate.
-/
inductive RecoveredCertificate
    (G : DependencyGraph) (roots : List Obligation)
    (Old New : Obligation → Prop) : Obligation → Prop where
  | inherited {o : Obligation}
      (hUnaffected : ¬ Affected G roots o)
      (hOld : Old o) :
      RecoveredCertificate G roots Old New o
  | recertified {o : Obligation}
      (hAffected : Affected G roots o)
      (hNew : New o) :
      RecoveredCertificate G roots Old New o

/-- Soundness of the selective certificate-source rule. -/
theorem recovered_certificate_sound
    (G : DependencyGraph) (roots : List Obligation)
    (Old New Target : Obligation → Prop)
    (oldSound : ∀ o, Old o → Target o)
    (newSound : ∀ o, New o → Target o)
    {o : Obligation}
    (h : RecoveredCertificate G roots Old New o) :
    Target o := by
  cases h with
  | inherited _ hOld => exact oldSound _ hOld
  | recertified _ hNew => exact newSound _ hNew

/--
If a prerequisite is invalidated, every dependent obligation is invalidated.
This is the closure property that prevents a dependent proof from retaining
an old certificate after one of its recorded prerequisites has gone stale.
-/
theorem invalidation_propagates
    (G : DependencyGraph) (roots : List Obligation)
    {prerequisite dependent : Obligation}
    (hInvalid : Affected G roots prerequisite)
    (hEdge : dependsOn G dependent prerequisite) :
    Affected G roots dependent :=
  Affected.dependent hInvalid hEdge

/-- A graph is recoverably certified when each accepted node has either
an unaffected old certificate or an affected-node replacement certificate. -/
def RecoverablyCertified
    (G : DependencyGraph) (roots accepted : List Obligation)
    (Old New : Obligation → Prop) : Prop :=
  ∀ o, o ∈ accepted →
    RecoveredCertificate G roots Old New o

/--
Selective recovery theorem: if every accepted node is certified from the
correct source (old outside the invalidation closure, replacement inside it),
and both certificate sources are sound for the same target semantics, then
every accepted node satisfies that target.
-/
theorem selective_recovery_sound_from_sources
    (G : DependencyGraph) (roots accepted : List Obligation)
    (Old New Target : Obligation → Prop)
    (oldSound : ∀ o, Old o → Target o)
    (newSound : ∀ o, New o → Target o)
    (hRecovered : RecoverablyCertified G roots accepted Old New) :
    ∀ o, o ∈ accepted → Target o := by
  intro o hAccepted
  exact recovered_certificate_sound G roots Old New Target
    oldSound newSound (hRecovered o hAccepted)

/--
A dependency-closed accepted set cannot contain a dependent while omitting
one of its prerequisites. This is a separate graph-integrity condition:
certificate soundness alone does not establish dependency completeness.
-/
theorem recovered_graph_dependency_closed
    (G : DependencyGraph) (accepted : List Obligation)
    (hClosed : DependencyClosed G accepted)
    {dependent prerequisite : Obligation}
    (hDependent : dependent ∈ accepted)
    (hEdge : dependsOn G dependent prerequisite) :
    prerequisite ∈ accepted :=
  hClosed dependent prerequisite hDependent hEdge

/-- Regression: the endpoint is invalidated by either benchmark root. -/
example :
    Affected benchmarkGraph [.inverseEstimatePaper_m4] .finalCMIEndpoint := by
  exact Affected.dependent
    (o := Obligation.finalCMIEndpoint)
    (prerequisite := Obligation.inverseEstimatePaper_m4)
    (Affected.root (by simp))
    (by
      change (Obligation.finalCMIEndpoint, Obligation.inverseEstimatePaper_m4) ∈ benchmarkGraph
      simp [benchmarkGraph])

example :
    Affected benchmarkGraph [.pressureFluxPaper] .finalCMIEndpoint := by
  exact Affected.dependent
    (o := Obligation.finalCMIEndpoint)
    (prerequisite := Obligation.pressureFluxPaper)
    (Affected.root (by simp))
    (by
      change (Obligation.finalCMIEndpoint, Obligation.pressureFluxPaper) ∈ benchmarkGraph
      simp [benchmarkGraph])


/--
An unaffected obligation cannot depend on an affected prerequisite.
This is the key selective-preservation property: invalidation closure is
downstream-closed, so its complement is closed against dependencies.
-/
theorem unaffected_dependency_prerequisite_is_unaffected
    (G : DependencyGraph) (roots : List Obligation)
    {dependent prerequisite : Obligation}
    (hUnaffected : ¬ Affected G roots dependent)
    (hEdge : dependsOn G dependent prerequisite) :
    ¬ Affected G roots prerequisite := by
  intro hPrerequisiteAffected
  exact hUnaffected (Affected.dependent hPrerequisiteAffected hEdge)

/-- The old and replacement certificate sources are disjoint by construction. -/
def InheritedFromOld
    (G : DependencyGraph) (roots : List Obligation)
    (Old : Obligation → Prop) (o : Obligation) : Prop :=
  ¬ Affected G roots o ∧ Old o

def RecertifiedFromNew
    (G : DependencyGraph) (roots : List Obligation)
    (New : Obligation → Prop) (o : Obligation) : Prop :=
  Affected G roots o ∧ New o

theorem old_and_new_recovery_sources_disjoint
    (G : DependencyGraph) (roots : List Obligation)
    (Old New : Obligation → Prop) (o : Obligation)
    (hOld : InheritedFromOld G roots Old o)
    (hNew : RecertifiedFromNew G roots New o) :
    False :=
  hOld.1 hNew.1

/--
Regression: the current provisional graph leaves the official-statement
obligation outside the inverse-estimate invalidation closure. This only tests
the encoded graph; it does not certify that the real proof has no such edge.
-/
example :
    ¬ Affected benchmarkGraph [.inverseEstimatePaper_m4]
      .officialStatement := by
  intro h
  cases h with
  | root hroot =>
      simp at hroot
  | dependent _ hedge =>
      change (.officialStatement, _) ∈ benchmarkGraph at hedge
      simp [benchmarkGraph] at hedge


end GATTS.CMI
