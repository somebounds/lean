import SomeBounds.Decoupling.ScalarTangent.CopiedMaximum
import SomeBounds.Decoupling.SymmetricSums

/-!
# From the copied maximum to the last sum

Fix the original outcome first. The remaining observations are
independent and symmetric, so reflection compares the maximum to
the terminal value. Integrate after applying the increasing loss.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Function unitInterval
open scoped ENNReal Classical
namespace SomeBounds.Decoupling.Travel
open SmallTail Tangent TangentGrowth

variable {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℕ m}
  {P : Measure Ω} {D : ℕ → Ω → ℝ} {F : ℕ → Ω → I → ℝ} {q : ℝ} {Φ : ℝ → ℝ}

def last (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := |path D n ω|

lemma last_meas (hd : ∀ i, Measurable (D i)) (n : ℕ) : Measurable (last D n) :=
  (Finset.measurable_fun_sum (Finset.range n) fun i _ => hd i).abs

lemma first_part (D : ℕ → Ω → ℝ) {n : ℕ} (i : Fin n) (ω : Ω) :
    (∑ j ∈ Finset.Iic i, D j.val ω) = path D (i.val+1) ω := by
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · exact fun j hj => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (show j ≤ i from Finset.mem_Iic.mp hj))
  · exact fun _ _ _ _ h => Fin.ext h
  · intro k hk
    have ht := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact ⟨⟨k,ht.trans_lt i.isLt⟩,Finset.mem_Iic.mpr ht,rfl⟩
  · exact fun _ _ => rfl

lemma reflected [IsProbabilityMeasure P] (hd : ∀ i, Measurable (D i))
    (hi : iIndepFun D P) (hs : ∀ i, IdentDistrib (D i) (-D i) P P)
    (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    P {ω | L < peak D n ω} ≤ 2 * P {ω | L < last D n ω} := by
  have hr := (Reflection.levy (X := fun j : Fin n => D j.val)
    (fun j => hd j.val) (hi.precomp Fin.val_injective)
    (fun j => (hs j.val).symm) L).1
  have hv (ω) : (∑ i : Fin n, D i.val ω) = path D n ω :=
    Fin.sum_univ_eq_sum_range (fun j => D j ω) n
  simp only [Real.norm_eq_abs,hv,first_part] at hr
  rw [peak_event]
  refine (measure_mono ?_).trans hr
  rintro ω ⟨k,hk,hu⟩
  cases k with
  | zero => simp [path,not_lt.mpr hL] at hu
  | succ k => exact ⟨⟨k,hk⟩,hu⟩

lemma closed_tail [IsFiniteMeasure P] {M N : Ω → ℝ} (mn : Measurable N)
    (ht : ∀ L, 0 ≤ L → P {ω | L < M ω} ≤ 2 * P {ω | L < N ω})
    {r : ℝ} (hr : 0 < r) :
    P {ω | r ≤ M ω} ≤ 2 * P {ω | r ≤ N ω} := by
  obtain ⟨u,hu,hb,hl⟩ := exists_seq_strictMono_tendsto' hr
  let A (i : ℕ) := {ω | u i < N ω}
  have ha : Antitone A := fun _ _ h _ hx => (hu.monotone h).trans_lt hx
  have he : {ω | r ≤ N ω} = ⋂ i, A i := by
    ext ω
    rw [mem_iInter]
    exact ⟨fun h i => (hb i).2.trans_le h,
      fun h => le_of_tendsto hl (Filter.Eventually.of_forall fun i => (show u i < N ω from h i).le)⟩
  rw [he,ha.measure_iInter (μ := P)
    (fun _ => (measurableSet_lt measurable_const mn).nullMeasurableSet)
    ⟨0,measure_ne_top P _⟩,ENNReal.mul_iInf_of_ne (by simp) (by simp)]
  have sub (i) : {ω | r ≤ M ω} ⊆ {ω | u i < M ω} := fun _ hx => (hb i).2.trans_le hx
  exact le_iInf fun i => (measure_mono (sub i)).trans (ht _ (hb i).1.le)

lemma transfer [IsFiniteMeasure P] {M N : Ω → ℝ} (hm : ∀ ω, 0 ≤ M ω) (hn : ∀ ω, 0 ≤ N ω)
    (mn : Measurable N) (h0 : Φ 0 = 0) (hmono : MonotoneOn Φ (Ici 0))
    (ht : ∀ L, 0 ≤ L → P {ω | L < M ω} ≤ 2 * P {ω | L < N ω})
    (t : ℝ) (ht0 : 0 < t) :
    P {ω | t < Φ (M ω)} ≤ 2 * P {ω | t < Φ (N ω)} := by
  let B := Ici (0:ℝ) ∩ {x | Φ x ≤ t}
  by_cases h : ∀ x ≥ 0, Φ x ≤ t
  · have he : {ω | t < Φ (M ω)} = ∅ := Set.eq_empty_of_forall_notMem
      fun ω => (h _ (hm ω)).not_gt
    rw [he,measure_empty]
    exact bot_le
  push Not at h
  obtain ⟨y,hy,hu⟩ := h
  have hz : 0 ∈ B := ⟨le_refl (0:ℝ),h0.le.trans ht0.le⟩
  have hb : BddAbove B := ⟨y,fun x hx => le_of_not_gt fun h' =>
    hu.not_ge ((hmono hy hx.1 h'.le).trans hx.2)⟩
  by_cases hs : sSup B ∈ B
  · have he (X : Ω → ℝ) (hx : ∀ ω, 0 ≤ X ω) :
        {ω | t < Φ (X ω)} = {ω | sSup B < X ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun ha => lt_of_not_ge fun h' => ha.not_ge ((hmono (hx ω) hs.1 h').trans hs.2)
      exact fun ha => lt_of_not_ge fun h' => ha.not_ge (le_csSup hb ⟨hx ω,h'⟩)
    rw [he _ hm,he _ hn]
    exact ht _ hs.1
  have hp : 0 < sSup B := lt_of_le_of_ne (le_csSup hb hz) fun he => hs (he ▸ hz)
  have he (X : Ω → ℝ) (hx : ∀ ω, 0 ≤ X ω) :
      {ω | t < Φ (X ω)} = {ω | sSup B ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro ha
      apply le_of_not_gt
      intro h'
      obtain ⟨b,hb',hlt⟩ := exists_lt_of_lt_csSup ⟨0,hz⟩ h'
      exact ha.not_ge ((hmono (hx ω) hb'.1 hlt.le).trans hb'.2)
    intro ha
    apply lt_of_not_ge
    intro h'
    have heq := le_antisymm ha (le_csSup hb ⟨hx ω,h'⟩)
    exact hs (heq.symm ▸ (show X ω ∈ B from ⟨hx ω,h'⟩))
  rw [he _ hm,he _ hn]
  exact closed_tail mn ht hp

lemma integrate_reflection [IsProbabilityMeasure P] {M N : Ω → ℝ}
    (hm : ∀ ω, 0 ≤ M ω) (hn : ∀ ω, 0 ≤ N ω) (mm : Measurable M) (mn : Measurable N)
    (hc : Measurable Φ) (h0 : Φ 0 = 0) (hmono : MonotoneOn Φ (Ici 0))
    (ht : ∀ L, 0 ≤ L → P {ω | L < M ω} ≤ 2 * P {ω | L < N ω}) :
    cost P Φ M ≤ 2 * cost P Φ N := by
  have eq (X : Ω → ℝ) (hx : ∀ ω, 0 ≤ X ω) (mx : Measurable X) :
      cost P Φ X = ∫⁻ t in Ioi (0:ℝ), P {ω | t < Φ (X ω)} :=
    lintegral_eq_lintegral_meas_lt P
      (Filter.Eventually.of_forall fun ω => h0.symm.le.trans (hmono (le_refl (0:ℝ)) (hx ω) (hx ω)))
      (hc.comp mx).aemeasurable
  rw [eq _ hm mm,eq _ hn mn,← lintegral_const_mul' _ _ (by simp)]
  exact setLIntegral_mono' measurableSet_Ioi (transfer hm hn mn h0 hmono ht)

theorem terminal [IsProbabilityMeasure P] (h : ∀ i, Draw P (ℱ i) (D i) (F i))
    (hy : ∀ i ω, IdentDistrib (F i ω) (-F i ω) volume volume)
    (n : ℕ) (hc : Measurable Φ) (h0 : Φ 0 = 0) (hmono : MonotoneOn Φ (Ici 0)) :
    cost (P.prod uniforms) Φ (peak (copy F) n) ≤
      2 * cost (P.prod uniforms) Φ (last (copy F) n) := by
  have mc (i) : Measurable (copy F i) := (draw_meas (h i)).mono ((enlarged ℱ).le _) le_rfl
  have eq (f : Ω × Seeds → ℝ) (hf : Measurable f) :
      cost (P.prod uniforms) Φ f = ∫⁻ ω, cost uniforms Φ (fun u => f (ω,u)) ∂P :=
    lintegral_prod _ (hc.comp hf).ennreal_ofReal.aemeasurable
  rw [eq _ (peak_meas mc n),eq _ (last_meas mc n),← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_mono
  intro ω
  have hx := sample_meas h ω
  exact integrate_reflection (peak_nn _ _) (fun u => abs_nonneg (path (sample F ω) n u))
    (peak_meas hx n) (last_meas hx n) hc h0 hmono
    (fun _ hL => reflected hx (independence h ω) (sample_symm h hy ω) n hL)

end SomeBounds.Decoupling.Travel
end
