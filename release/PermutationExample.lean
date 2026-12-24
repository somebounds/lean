import SomeBounds.Interfaces.PermutationSymmetrization
open MeasureTheory ProbabilityTheory
noncomputable section
namespace SomeBounds.Symmetrizable
open PermutationSymmetrization

instance (n : ℕ) : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
instance (n : ℕ) : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

theorem flat_uniform {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] :
    FlatLaw (uniformOn (Set.univ : Set S)) := fun s => by
  rw [uniformOn_univ, Measure.count_singleton, one_div]

abbrev unif : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩
abbrev rowsLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => unif
abbrev permLaw (n : ℕ) : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
abbrev rankLaw (n : ℕ) [NeZero n] : Measure (Fin n) := uniformOn Set.univ
abbrev Space (n : ℕ) := (Fin n → ℝ) × Equiv.Perm (Fin n) × (Fin n → Fin n)
abbrev drawLaw (n : ℕ) [NeZero n] : Measure (Fin n → Fin n) := Measure.pi fun _ => rankLaw n

theorem coordinates {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {n : ℕ} {l : Measure S}
    [IsProbabilityMeasure l] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → Fin n → S}
    (h : MeasurePreserving f P (Measure.pi fun _ => l)) :
    iIndepFun (fun i ω => f ω i) P ∧ ∀ i, MeasurePreserving (fun ω => f ω i) P l := by
  have e (i) := (measurePreserving_eval (fun _ : Fin n => l) i).comp h
  refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun i => (e i).aemeasurable).2 ?_, e⟩
  exact h.map_eq.trans (congrArg _ (funext fun i => (e i).map_eq.symm))

/-- Uniform data, a uniform permutation and independent uniform ranks, all independent, at every cutoff. -/
theorem permuted_example (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    AssignmentFamily ((rowsLaw n).prod ((permLaw n).prod (drawLaw n)))
      (fun i (ω : Space n) => ω.1 i) (fun (k : Fin n) i ω => decide (ω.2.1 i ≤ k))
      (fun k i ω => decide (ω.2.2 i ≤ k)) (2 * cD) 12 := by
  have : IsProbabilityMeasure (permLaw n) := inferInstance
  have : IsProbabilityMeasure (rankLaw n) := inferInstance
  let Q := (permLaw n).prod (drawLaw n)
  let P := (rowsLaw n).prod Q
  have a : MeasurePreserving Prod.fst P (rowsLaw n) := measurePreserving_fst
  have b : MeasurePreserving Prod.snd P Q := measurePreserving_snd
  have b1 : MeasurePreserving (fun ω => ω.2.1) P (permLaw n) := measurePreserving_fst.comp b
  have b2 : MeasurePreserving (fun ω => ω.2.2) P (drawLaw n) := measurePreserving_snd.comp b
  obtain ⟨iA, A⟩ := coordinates a
  obtain ⟨iB, B⟩ := coordinates b2
  have ind : IndepFun Prod.fst Prod.snd P :=
    indepFun_iff_map_prod_eq_prod_map_map a.aemeasurable b.aemeasurable |>.2 (by
      rw [a.map_eq, b.map_eq]; exact Measure.map_id)
  exact permuted_assignment (K := Fin n) hn (fun i (ω : Space n) => ω.1 i) (fun ω : Space n => ω.2.1)
    (fun i (ω : Space n) => ω.2.2 i)
    (fun i => (A i).measurable) b1.measurable (fun i => (B i).measurable) iA iB
    (ind.comp measurable_id measurable_fst) (ind.comp measurable_id measurable_snd)
    (by rw [b1.map_eq]; exact flat_uniform) (rankLaw n) flat_uniform (fun i => (B i).map_eq) id

end SomeBounds.Symmetrizable
#print axioms SomeBounds.Symmetrizable.permuted_assignment
#print axioms SomeBounds.Symmetrizable.permuted_example
#print axioms SomeBounds.PermutationSymmetrization.variance_permuted_empirical
#print axioms SomeBounds.PermutationSymmetrization.duembgen
#print axioms SomeBounds.RandomTransposition.poincare_positive
#print SomeBounds.PermutationSymmetrization.cD
#print SomeBounds.PermutationSymmetrization.upperLoss
