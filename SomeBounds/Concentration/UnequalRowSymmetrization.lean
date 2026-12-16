import Mathlib

/-! Finite one-sided symmetrization for independent, integrable, row-dependent observations
and passage from finite prefixes to a countable class. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace UnequalRowSymmetrization

theorem signed_pair_split {n k : ℕ} [NeZero k] (u v : Fin k → Fin n → ℝ) :
    let S := fun (w : Fin k → Fin n → ℝ) (b : Fin n → Bool) =>
      ⨆ j, ∑ i, (if b i then (-1 : ℝ) else 1) * w j i
    (∑ b, S (fun j i => u j i - v j i) b) ≤ (∑ b, S u b) + ∑ b, S v b := by
  classical
  intro S
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨(fun b i => !(b i)), (fun b i => !(b i)), (fun b => by funext i; simp), (fun b => by funext i; simp)⟩
  have point (b : Fin n → Bool) : S (fun j i => u j i - v j i) b ≤ S u b + S v (e b) := by
    apply ciSup_le
    intro j
    calc
      _ = (∑ i, (if b i then (-1 : ℝ) else 1) * u j i) +
          ∑ i, (if (e b) i then (-1 : ℝ) else 1) * v j i := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        change _ = _ + (if !(b i) then (-1 : ℝ) else 1) * _
        cases b i <;> simp <;> ring
      _ ≤ _ := by
        unfold S
        apply add_le_add
        · exact le_ciSup (Set.finite_range (fun l => ∑ i, (if b i then (-1 : ℝ) else 1) * u l i)).bddAbove j
        · exact le_ciSup (Set.finite_range (fun l => ∑ i, (if (e b) i then (-1 : ℝ) else 1) * v l i)).bddAbove j
  calc
    _ ≤ ∑ b, (S u b + S v (e b)) := Finset.sum_le_sum fun b _ => point b
    _ = _ := by rw [Finset.sum_add_distrib, e.sum_comp]

noncomputable def signSum {n k : ℕ} (w : Fin k → Fin n → ℝ) : ℝ :=
  ∑ b : Fin n → Bool, ⨆ j, ∑ i, (if b i then (-1 : ℝ) else 1) * w j i

theorem split_marginals {n k : ℕ} [NeZero k] {R : Type*} [MeasurableSpace R]
    (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (w : (Fin n → R) → Fin k → Fin n → ℝ)
    (hi : Integrable (fun x => signSum (w x)) (Measure.pi P))
    (hd : Integrable (fun x : (Fin n → R) × (Fin n → R) =>
      signSum (fun j i => w x.1 j i - w x.2 j i)) ((Measure.pi P).prod (Measure.pi P))) :
    (∫ q : Fin n → R × R, signSum (fun j i =>
      w (fun t => (q t).1) j i - w (fun t => (q t).2) j i)
      ∂Measure.pi (fun i => (P i).prod (P i))) ≤
      2 * ∫ x, signSum (w x) ∂Measure.pi P := by
  let μ := Measure.pi P
  let f := fun x => signSum (w x)
  let d := fun x : (Fin n → R) × (Fin n → R) => signSum (fun j i => w x.1 j i - w x.2 j i)
  have hp := measurePreserving_arrowProdEquivProdArrow R R (Fin n) P P
  change (∫ q, d ((MeasurableEquiv.arrowProdEquivProdArrow R R (Fin n)) q) ∂_) ≤ _
  rw [hp.integral_comp']
  calc
    _ ≤ ∫ x : (Fin n → R) × (Fin n → R), f x.1 + f x.2 ∂μ.prod μ :=
      integral_mono hd ((hi.comp_fst μ).add (hi.comp_snd μ)) (fun x => signed_pair_split (w x.1) (w x.2))
    _ = _ := by rw [integral_add (hi.comp_fst μ) (hi.comp_snd μ)]; rw [integral_fun_fst (μ := μ) (ν := μ) f, integral_fun_snd (μ := μ) (ν := μ) f]; simp [μ,two_mul,f]

theorem integrable_max {k : ℕ} [NeZero k] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Fin k → Ω → ℝ} (hf : ∀ j, Integrable (f j) μ) :
    Integrable (fun x => ⨆ j, f j x) μ := by
  apply (integrable_finsetSum Finset.univ (fun i _ => (hf i).norm)).mono'
  · exact (AEMeasurable.iSup (fun i => (hf i).aemeasurable)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => f j x)
    rw [← hj]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (f i x)) (Finset.mem_univ j)

/-- The sign of a Boolean, as in `signSum`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

def swapRec {R : Type*} (b : Bool) (q : R × R) : R × R := if b then q.swap else q

variable {R : Type*} [MeasurableSpace R] {n k : ℕ}

theorem symmetrize [NeZero k] (P : Fin n → Measure R) [∀ i, IsProbabilityMeasure (P i)]
    (g : Fin k → Fin n → R → ℝ) (hm : ∀ j i, Measurable (g j i))
    (hg : ∀ j i, Integrable (g j i) (P i)) :
    let μ := Measure.pi P
    let U := fun (j : Fin k) (x : Fin n → R) => (∑ i, g j i (x i)) / n
    (∫ x, ⨆ j, (∫ z, U j z ∂μ) - U j x ∂μ) ≤
      2 * (∫ x, signSum (fun j i => g j i (x i)) ∂μ) / Fintype.card (Fin n → Bool) / n := by
  classical
  intro μ U
  have hw (j : Fin k) (i : Fin n) : Integrable (fun x : Fin n → R => g j i (x i)) μ :=
    (measurePreserving_eval P i).integrable_comp_of_integrable (hg j i)
  have hwm (j : Fin k) (i : Fin n) : Measurable (fun x : Fin n → R => g j i (x i)) :=
    (hm j i).comp (measurable_pi_apply i)
  have hU (j : Fin k) : Integrable (U j) μ :=
    (integrable_finsetSum _ fun i _ => hw j i).div_const _
  let G := fun q : (Fin n → R) × (Fin n → R) => ⨆ j, U j q.1 - U j q.2
  have hG : Integrable G (μ.prod μ) :=
    integrable_max fun j => ((hU j).comp_fst μ).sub ((hU j).comp_snd μ)
  -- ghost sample
  have ghost : (∫ x, ⨆ j, (∫ z, U j z ∂μ) - U j x ∂μ) ≤ ∫ q, G q ∂μ.prod μ := by
    rw [integral_prod_symm G hG]
    refine integral_mono_ae (integrable_max fun j => (integrable_const _).sub (hU j))
      hG.swap.integral_prod_left ?_
    filter_upwards [hG.prod_left_ae] with x hx
    refine ciSup_le fun j => ?_
    have he : (∫ z, U j z - U j x ∂μ) = (∫ z, U j z ∂μ) - U j x := by
      rw [integral_sub (hU j) (integrable_const _)]; simp
    rw [← he]
    exact integral_mono ((hU j).sub (integrable_const _)) hx
      (fun z => le_ciSup (f := fun i => U i z - U i x) (Set.finite_range _).bddAbove j)
  -- move to paired coordinates
  let ν := Measure.pi fun i => (P i).prod (P i)
  have hp := measurePreserving_arrowProdEquivProdArrow R R (Fin n) P P
  let e := MeasurableEquiv.arrowProdEquivProdArrow R R (Fin n)
  let Δ := fun (q : Fin n → R × R) (j : Fin k) (i : Fin n) => g j i (q i).1 - g j i (q i).2
  have paired : (∫ q, G q ∂μ.prod μ) = (∫ q, ⨆ j, ∑ i, Δ q j i ∂ν) / n := by
    rw [← hp.integral_comp' G, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h1 : (⨆ j, (∑ i, Δ q j i) / (n : ℝ)) = (⨆ j, ∑ i, Δ q j i) / n := by
      apply le_antisymm
      · exact ciSup_le fun j => div_le_div_of_nonneg_right
          (le_ciSup (Set.finite_range fun j => ∑ i, Δ q j i).bddAbove j) (Nat.cast_nonneg _)
      · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j => ∑ i, Δ q j i)
        rw [← hj]
        exact le_ciSup (f := fun j => (∑ i, Δ q j i) / (n : ℝ)) (Set.finite_range _).bddAbove j
    dsimp only
    rw [← h1]
    show (⨆ j, U j (e q).1 - U j (e q).2) = _
    congr 1; funext j
    show (∑ i, g j i ((e q).1 i)) / (n : ℝ) - (∑ i, g j i ((e q).2 i)) / n = (∑ i, Δ q j i) / n
    rw [← sub_div, ← Finset.sum_sub_distrib]
    rfl
  -- sign swaps
  have hΔm (j : Fin k) (i : Fin n) : Measurable fun q : Fin n → R × R => Δ q j i :=
    ((hm j i).comp (measurable_fst.comp (measurable_pi_apply i))).sub
      ((hm j i).comp (measurable_snd.comp (measurable_pi_apply i)))
  have signed (b : Fin n → Bool) :
      (∫ q, ⨆ j, ∑ i, (if b i then (-1 : ℝ) else 1) * Δ q j i ∂ν) = ∫ q, ⨆ j, ∑ i, Δ q j i ∂ν := by
    have hT : MeasurePreserving (fun (q : Fin n → R × R) i => swapRec (b i) (q i)) ν ν := by
      apply measurePreserving_pi
      intro i
      cases b i
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    have hFm : Measurable fun q : Fin n → R × R => ⨆ j, ∑ i, Δ q j i :=
      Measurable.iSup fun j => Finset.measurable_sum _ fun i _ => hΔm j i
    have eq (q : Fin n → R × R) : (⨆ j, ∑ i, (if b i then (-1 : ℝ) else 1) * Δ q j i) =
        ⨆ j, ∑ i, Δ (fun i => swapRec (b i) (q i)) j i := by
      congr 1; funext j; refine sum_congr rfl fun i _ => ?_
      by_cases hb : b i <;> simp [swapRec, Δ, hb]
    simp_rw [eq]
    rw [← integral_map hT.measurable.aemeasurable
      (hFm.aestronglyMeasurable.mono_ac hT.map_eq.absolutelyContinuous), hT.map_eq]
  have hS (v : (Fin n → R × R) → Fin k → Fin n → ℝ) (hv : ∀ j i, Integrable (fun q => v q j i) ν)
      (b : Fin n → Bool) :
      Integrable (fun q => ⨆ j, ∑ i, (if b i then (-1 : ℝ) else 1) * v q j i) ν :=
    integrable_max fun j => integrable_finsetSum _ fun i _ => (hv j i).const_mul _
  have hΔ (j : Fin k) (i : Fin n) : Integrable (fun q => Δ q j i) ν :=
    (measurePreserving_eval (fun i => (P i).prod (P i)) i).integrable_comp_of_integrable
      (g := fun z : R × R => g j i z.1 - g j i z.2)
      (((hg j i).comp_fst (P i)).sub ((hg j i).comp_snd (P i)))
  have uniform : (∫ q, ⨆ j, ∑ i, Δ q j i ∂ν) =
      (∫ q, signSum (Δ q) ∂ν) / Fintype.card (Fin n → Bool) := by
    unfold signSum
    rw [integral_finsetSum _ fun b _ => hS Δ hΔ b]
    rw [sum_congr rfl fun b _ => signed b, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have hsw : Integrable (fun x => signSum (fun j i => g j i (x i))) μ :=
    integrable_finsetSum _ fun b _ => integrable_max fun j =>
      integrable_finsetSum _ fun i _ => (hw j i).const_mul _
  have hsd : Integrable (fun x : (Fin n → R) × (Fin n → R) =>
      signSum (fun j i => g j i (x.1 i) - g j i (x.2 i))) (μ.prod μ) :=
    integrable_finsetSum _ fun b _ => integrable_max fun j =>
      integrable_finsetSum _ fun i _ =>
        (((hw j i).comp_fst μ).sub ((hw j i).comp_snd μ)).const_mul _
  have split := split_marginals P (fun x j i => g j i (x i)) hsw hsd
  calc (∫ x, ⨆ j, (∫ z, U j z ∂μ) - U j x ∂μ) ≤ ∫ q, G q ∂μ.prod μ := ghost
    _ = (∫ q, signSum (Δ q) ∂ν) / Fintype.card (Fin n → Bool) / n := by rw [paired, uniform]
    _ ≤ 2 * (∫ x, signSum (fun j i => g j i (x i)) ∂μ) / Fintype.card (Fin n → Bool) / n := by
        gcongr

/-- Countable families: a bounded-above increasing limit of finite prefixes. -/
theorem prefix_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → ℝ) (hF : ∀ j, Integrable (F j) μ) (B : ℝ) (hb : ∀ j x, F j x ≤ B) (L : ℝ)
    (hL : ∀ m : ℕ, (∫ x, ⨆ j : Fin (m + 1), F j.val x ∂μ) ≤ L) :
    (∫ x, ⨆ j, F j x ∂μ) ≤ L := by
  let M := fun (m : ℕ) x => ⨆ j : Fin (m + 1), F j.val x
  have ub (m : ℕ) (x : Ω) : M m x ≤ B := ciSup_le fun j => hb j.val x
  have lb (m : ℕ) (x : Ω) : F 0 x ≤ M m x :=
    le_ciSup (f := fun j : Fin (m + 1) => F j.val x) (Set.finite_range _).bddAbove 0
  have mono (x : Ω) : Monotone fun m => M m x := by
    intro m l h; apply ciSup_le; intro j
    exact le_ciSup (f := fun i : Fin (l + 1) => F i.val x) (Set.finite_range _).bddAbove
      ⟨j.val, by omega⟩
  have hbd (x : Ω) : BddAbove (Set.range fun j => F j x) := ⟨B, Set.forall_mem_range.2 fun j => hb j x⟩
  have lim (x : Ω) : Tendsto (fun m => M m x) atTop (𝓝 (⨆ j, F j x)) := by
    have b : BddAbove (Set.range fun m => M m x) := ⟨B, Set.forall_mem_range.2 fun m => ub m x⟩
    have eq : (⨆ m, M m x) = ⨆ j, F j x := le_antisymm
      (ciSup_le fun m => ciSup_le fun j => le_ciSup (hbd x) j.val)
      (ciSup_le fun j => (le_ciSup (f := fun i : Fin (j + 1) => F i.val x)
        (Set.finite_range _).bddAbove ⟨j, by omega⟩).trans (le_ciSup b j))
    exact eq ▸ tendsto_atTop_ciSup (mono x) b
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence
    (fun x => |F 0 x| + |B|) (fun m => ?_) ((hF 0).abs.add (integrable_const _)) (fun m => ?_)
    (Eventually.of_forall lim)) (Eventually.of_forall hL)
  · exact (AEMeasurable.iSup fun j : Fin (m + 1) => (hF j.val).aemeasurable).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (F 0 x), abs_nonneg B, lb m x]
    · linarith [le_abs_self B, abs_nonneg (F 0 x), ub m x]

end UnequalRowSymmetrization
