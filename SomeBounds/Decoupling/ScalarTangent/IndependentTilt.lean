import SomeBounds.Decoupling.ScalarTangent.TiltBound

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ProbabilityTheory

namespace SomeBounds.Decoupling.SmallTail
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {L t s : ℝ}

def clip (L x : ℝ) := if |x| ≤ 2*L then x else 0

lemma clip_meas (L : ℝ) : Measurable (clip L) :=
  Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_id measurable_const

lemma clip_odd (L x : ℝ) : clip L (-x) = -clip L x := by
  simp [clip,apply_ite (fun x : ℝ => -x)]

lemma clip_bound (hL : 0 ≤ L) (x : ℝ) : |clip L x| ≤ 2*L := by
  unfold clip
  split_ifs with h
  · exact h
  · simp; linarith

lemma clip_event (Y : ℕ → Ω → ℝ) (L : ℝ) (n : ℕ) :
    event (fun i => clip L ∘ Y i) L n ⊆ event Y L n := by
  rintro ω ⟨k,hk,he⟩
  by_contra hh
  have hu (i) (hi : i ≤ n) : |path Y i ω| ≤ L := le_of_not_gt fun h => hh ⟨i,hi,h⟩
  have heq : path (fun i => clip L ∘ Y i) k ω = path Y k ω := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.mem_range.mp hi
    have hsub : Y i ω = path Y (i+1) ω - path Y i ω := by simp [path,Finset.sum_range_succ]
    have hb : |Y i ω| ≤ 2*L := by
      rw [hsub]
      exact (abs_sub _ _).trans (by linarith [hu i (by omega),hu (i+1) (by omega)])
    simp [clip,hb]
  rw [heq] at he
  exact (hu k hk).not_gt he

abbrev fieldAt (Y : ℕ → Ω → ℝ) (i : ℕ) :=
  (inferInstance : MeasurableSpace ℝ).comap (Y i)

def past (Y : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Y i)) : Filtration ℕ m where
  seq n := ⨆ i ∈ Iio n, fieldAt Y i
  mono' _ _ h := iSup₂_le fun i hi =>
    le_iSup₂_of_le i (mem_Iio.mpr ((mem_Iio.mp hi).trans_le h)) le_rfl
  le' _ := iSup₂_le fun i _ => (hm i).comap_le

lemma past_meas (hm : ∀ i, Measurable (Y i)) (i : ℕ) :
    Measurable[past Y hm (i+1)] (Y i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i (mem_Iio.mpr (Nat.lt_succ_self i))
    (show fieldAt Y i ≤ fieldAt Y i from le_rfl))

def moment (P : Measure Ω) (Y : ℕ → Ω → ℝ) (L t : ℝ) (i : ℕ) :=
  ∫ ω, exp (t * clip L (Y i ω)) ∂P

lemma moment_ge (hm : ∀ i, Measurable (Y i)) (hL : 0 ≤ L)
    (hy : ∀ i, IdentDistrib (Y i) (-Y i) P P) (t : ℝ) (i : ℕ) :
    1 ≤ moment P Y L t i := by
  let f := fun x => exp (t * clip L x)
  have mf : Measurable f := ((clip_meas L).const_mul t).exp
  have he := (hy i).comp mf
  have hf : Integrable (f ∘ Y i) P := by
    refine (integrable_const (exp (|t| * (2*L)))).mono' (mf.comp (hm i)).aestronglyMeasurable ?_
    exact ae_of_all _ (exp_bound (Z := fun i => clip L ∘ Y i)
      (fun j ω => clip_bound hL (Y j ω)) t i)
  have hh : (∫ _ : Ω, (2 : ℝ) ∂P) ≤ ∫ ω, (f ∘ Y i) ω + (f ∘ (-Y i)) ω ∂P := by
    refine integral_mono (integrable_const _) (hf.add (he.integrable_snd hf)) fun ω => ?_
    change 2 ≤ exp (t * clip L (Y i ω)) + exp (t * clip L (-Y i ω))
    rw [clip_odd,mul_neg]
    linarith [Real.add_one_le_exp (t * clip L (Y i ω)),
      Real.add_one_le_exp (-(t * clip L (Y i ω)))]
  rw [integral_const,probReal_univ,one_smul,integral_add hf (he.integrable_snd hf),
    ← he.integral_eq] at hh
  change 1 ≤ ∫ ω, (f ∘ Y i) ω ∂P
  linarith

lemma moment_cond (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P) (L t : ℝ) (i : ℕ) :
    P[fun ω => exp (t * clip L (Y i ω)) | past Y hm i] =ᵐ[P]
      fun _ => moment P Y L t i := by
  have ha : Measurable[fieldAt Y i] (Y i) := Measurable.of_comap_le le_rfl
  have he := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hind.iIndep
    (show Disjoint {i} (Iio i) by simp)
  have ht : fieldAt Y i ≤ ⨆ j ∈ ({i} : Set ℕ), fieldAt Y j :=
    le_iSup₂_of_le i (mem_singleton i) le_rfl
  have hi : Indep (fieldAt Y i) (past Y hm i) P :=
    (Indep_iff _ _ _).mpr fun _ _ hu hv => (Indep_iff _ _ _).mp he _ _ (ht _ hu) hv
  exact condExp_indep_eq (hm i).comap_le ((past Y hm).le i)
    ((((clip_meas L).comp ha).const_mul t).exp.stronglyMeasurable) hi

theorem truncated (hm : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (hy : ∀ i, IdentDistrib (Y i) (-Y i) P P) (hL : 0 ≤ L)
    (hs : |t| * L ≤ s) (n : ℕ) (ht : P.real (event Y L n) * exp (3*s) ≤ 1/2) :
    denom (moment P Y L t) n ≤ 2 * exp s := by
  exact small_tail (Z := fun i => clip L ∘ Y i) hL
    (fun i ω => clip_bound hL (Y i ω)) (fun i => (clip_meas L).comp (past_meas hm i))
    (moment_ge hm hL hy t) (moment_cond hm hind L t) hs n
    ((mul_le_mul_of_nonneg_right (measureReal_mono (clip_event Y L n)
      (measure_ne_top P _)) (exp_pos _).le).trans ht)

end SomeBounds.Decoupling.SmallTail
end
