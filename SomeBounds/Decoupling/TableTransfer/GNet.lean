import SomeBounds.Vendor.SLT.GaussianLipConcen

/-!
# A uniform lower bound on probabilities gives a finite set of centers
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen


variable {Ω T : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : T → Set Ω) {c : ℝ}

lemma pack_limit (hc : 0 < c) (hm : ∀ t, MeasurableSet (V t)) (hp : ∀ t, c ≤ μ.real (V t))
    (s : Finset T) (hs : (s : Set T).PairwiseDisjoint V) :
    (s.card : ℝ) ≤ 1/c := by
  rw [le_div_iff₀ hc]
  have hh := sum_le_sum (s := s) (fun i _ => hp i)
  rw [sum_const,nsmul_eq_mul,← measureReal_biUnion_finset hs (fun i _ => hm i)] at hh
  rw [← probReal_univ (μ := μ)]
  exact hh.trans (measureReal_mono (Set.subset_univ _))

lemma maximal_packing (hc : 0 < c) (hm : ∀ t, MeasurableSet (V t))
    (hp : ∀ t, c ≤ μ.real (V t)) :
    ∃ s : Finset T, (s.card : ℝ) ≤ 1/c ∧ ∀ t, ∃ i ∈ s, (V t ∩ V i).Nonempty := by
  by_contra! h
  have enough (n : ℕ) : ∃ s : Finset T, s.card = n ∧ (s : Set T).PairwiseDisjoint V := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ n ih =>
      obtain ⟨s,hs,hd⟩ := ih
      obtain ⟨t,he⟩ := h s (pack_limit μ V hc hm hp s hd)
      have ht (i) (hi : i ∈ s) (ha : (V t ∩ V i).Nonempty) : False :=
        ha.ne_empty (he i hi)
      have nt : t ∉ s := by
        intro hi
        have he : V t = ∅ := by
          by_contra hn
          obtain ⟨z,hz⟩ := Set.nonempty_iff_ne_empty.mpr hn
          exact ht t hi ⟨z,hz,hz⟩
        have hu := hp t
        rw [he,measureReal_empty] at hu
        exact hc.not_ge hu
      refine ⟨insert t s,by rw [card_insert_of_notMem nt,hs],?_⟩
      refine Set.pairwiseDisjoint_iff.mpr ?_
      intro i hi j hj hab
      rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
      · rfl
      · exact (ht _ hj' hab).elim
      · obtain ⟨z,hz,hz'⟩ := hab
        exact (ht _ hi' ⟨z,hz',hz⟩).elim
      · exact Set.pairwiseDisjoint_iff.mp hd hi' hj' hab
  obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
  obtain ⟨s,rfl,hs⟩ := enough n
  exact hn.not_ge (pack_limit μ V hc hm hp s hs)

end SomeBounds.Decoupling.Contraction
end
