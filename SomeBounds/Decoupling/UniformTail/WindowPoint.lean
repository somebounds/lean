import SomeBounds.Decoupling.UniformTail.WindowFiber

/-!
# When all the other ordinary sums are small

The initial sum for one kernel must fall inside a ball beyond the
threshold. For each smaller threshold the kernel is fixed by the
rectangle alone. The initial sample remains free.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.StrictWindow
open Rectangular

variable {m : ℕ} {S E H : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    {D : Fin m → Type*} [∀ j, Fintype (D j)] (ν : Measure S) [IsProbabilityMeasure ν]
    (h : H → (Fin m → S) → E) (t : ℝ)

def other (b : ℕ) (D : Fin m → Type*) [∀ j, Fintype (D j)] :=
  ⋃ a ∈ rest m, combine b D ⁻¹' onSet h t (chosen D b a)

def quiet (b : ℕ) (y : (Σ j, D j) → S) (u : ℝ) : Set (Fin b → S) :=
  {x | ∀ a ∈ rest m, ∀ l, ‖ordinary (chosen D b a) (entries (h l) (combine b D (x,y)))‖ ≤
    max u 0}

lemma quiet_mono (b : ℕ) (y : (Σ j, D j) → S) : Monotone (quiet h b y) :=
  fun _ _ huv _ hx a ha l => (hx a ha l).trans (max_le_max huv le_rfl)

lemma to_quiet (hm : 0 < m) (b : ℕ) (y : (Σ j, D j) → S) (x : Fin b → S)
    (hx : (x,y) ∉ other h t b D) : ∃ u < t, x ∈ quiet h b y u := by
  let F (a : Fin m → Bool) (l : H) :=
    ordinary (chosen D b a) (entries (h l) (combine b D (x,y)))
  let M (a) := ⨆ l, ENNReal.ofReal ‖F a l‖
  have hr : (rest m).Nonempty := card_pos.mp (by
    have he : 0 < ((rest m).card : ℝ) := (rest_card m).symm ▸ rest_pos hm
    exact_mod_cast he)
  obtain ⟨a,ha,hu⟩ := exists_max_image (rest m) M hr
  have he : M a < ENNReal.ofReal t := lt_of_not_ge fun hl =>
    hx (Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,hl⟩⟩)
  have hf : M a ≠ ∞ := (he.trans_le le_top).ne
  have ht : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt he)
  have hi := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr he
  rw [ENNReal.toReal_ofReal ht.le] at hi
  refine ⟨(M a).toReal,hi,fun c hc l => ?_⟩
  exact le_trans ((ENNReal.ofReal_le_iff_le_toReal hf).mp
    ((le_iSup (fun j => ENNReal.ofReal ‖F c j‖) l).trans (hu c hc))) (le_max_left _ _)

variable {t} [NormedSpace ℝ E]

def originSign (m : ℕ) := weight (m := m) (fun _ => false)

def center (g : (Fin m → S) → E) (y : (Σ j, D j) → S) :=
  (m.factorial : ℝ) • unsigned D g y

omit [MeasurableSpace S] in
lemma large_coordinate (hm : 0 < m) (ht : 0 < t) (y : (Σ j, D j) → S)
    (hy : y ∈ box h t D) {u : ℝ} (hu : u < t) :
    ∃ l, t + (2^m - 1) * max u 0 < ‖center (h l) y‖ := by
  by_contra! he
  have hp : 0 < (m.factorial : ℝ) := by positivity
  have hd := mul_lt_mul_of_pos_left (max_lt hu ht) (rest_pos hm)
  have hlt : ENNReal.ofReal ((t + (2^m - 1) * max u 0) / m.factorial) <
      ENNReal.ofReal (2^m * t / m.factorial) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact div_lt_div_of_pos_right (by linarith) hp
  refine hlt.not_ge (le_trans hy (iSup_le fun l => ENNReal.ofReal_le_ofReal ?_))
  rw [le_div_iff₀ hp,mul_comm]
  simpa only [center,norm_smul,Real.norm_of_nonneg hp.le] using he l

theorem near_center (b : ℕ) (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (y : (Σ j, D j) → S) {u : ℝ} {x : Fin b → S} (hx : x ∈ quiet h b y u) (l : H) :
    ‖center (h l) y - originSign m • sumOn b (h l) x‖ ≤ (2^m - 1) * max u 0 := by
  let X := combine b D (x,y)
  let e := fun (j : Fin m) (_ : D j) => true
  let F (a : Fin m → Bool) := weight a • ordinary (chosen D b a) (entries (h l) X)
  have he : ∑ a, F a = center (h l) y := by
    refine (expansion (tag b D) (extend b e) (f := entries (h l) X)
      (fun i p => hs l (X ∘ i) p)).trans ?_
    rw [← product_eq]
    change (m.factorial : ℝ) • productSum e (h l) y = _
    simp [productSum,e,weight,sign,center,unsigned]
  have hz : F (fun _ => false) = originSign m • sumOn b (h l) x := by
    unfold F
    rw [empty_eq]
    rfl
  have hd : ∑ a ∈ rest m, F a = center (h l) y - originSign m • sumOn b (h l) x := by
    rw [← he,← hz]
    exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ _))
  rw [← hd,← rest_card,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  unfold F
  rw [norm_smul,Real.norm_eq_abs,abs_weight,one_mul]
  exact hx a ha l

end SomeBounds.Decoupling.StrictWindow
end
