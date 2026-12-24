import SomeBounds.Decoupling.TableTransfer.WidthCarry

/-!
# Summing over the two choices for the next slot
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.RowWidth
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)
  {I : Finset D} {F : Finset D} {ds : List D} {p R : ℝ}

lemma step_nn (D : Type*) [Fintype D] (p : ℝ) (hr : 1 ≤ R) : 0 ≤ stepCost D p R := by
  have ht := count_ge D
  unfold stepCost unitCost
  positivity

theorem iterate (hp : 2 ≤ p) (hr : 1 ≤ R) (hw : Width P p R) (hc : Canonical P h)
    (ho : ∀ d, OneRow (P.row (E := ℝ) d) p 1024)
    (hn : ds.Nodup) (hi : ∀ j ∈ ds, j ∉ I) (hf : ∀ j, j ∈ F ↔ j ∉ I ∧ j ∉ ds) :
    BanachMoments.average (ds.map P.row) (fun g => carry P g z F I p) h ≤
      (2 * stepCost D p R)^ds.length * budget P h p := by
  induction ds generalizing I F with
  | nil =>
    have he : F = univ \ I := by ext j; simp [hf]
    rw [he,List.map_nil,BanachMoments.average,List.length_nil,pow_zero,one_mul]
    exact finish_le P h z hp I
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hn
    have di := hi d List.mem_cons_self
    have df : d ∉ F := fun h' => (hf d |>.mp h').2 List.mem_cons_self
    have ti : ∀ j ∈ ds, j ∉ I := fun j hj => hi j (List.mem_cons_of_mem _ hj)
    have ti' : ∀ j ∈ ds, j ∉ insert d I := by
      intro j hj
      simp only [mem_insert,not_or]
      exact ⟨fun he => hd (he ▸ hj),ti j hj⟩
    have hf₁ : ∀ j, j ∈ F ↔ j ∉ insert d I ∧ j ∉ ds := by
      intro j
      simp only [hf,List.mem_cons,mem_insert,not_or]
      tauto
    have hf₂ : ∀ j, j ∈ insert d F ↔ j ∉ I ∧ j ∉ ds := by
      intro j
      by_cases he : j = d
      · subst j
        simp [di,hd]
      simp [hf,he]
    have ht' : ∀ t ∈ ds.map (P.row (E := ℝ)), Compatible (P.row d) t := by
      intro t h'
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h'
      exact distinct P (fun h₀ => hd (h₀ ▸ he))
    have c : (P.row d).centered h := centering P (hc d)
    rw [List.map_cons,BanachMoments.average]
    refine (average_le c ht' _
      (fun g => stepCost D p R * (carry P g z F (insert d I) p + carry P g z (insert d F) I p))
      (fun g hg => carry_step P g z F hp hr hw df di hg (ho d))).trans ?_
    rw [average_scale,BanachMoments.average_add,List.length_cons,pow_succ]
    refine (mul_le_mul_of_nonneg_left (add_le_add (ih ht ti' hf₁) (ih ht ti hf₂))
      (step_nn D p hr)).trans_eq ?_
    ring

lemma initial (p : ℝ) : carry P h z ∅ ∅ p = ‖h z‖^p := by
  have he : fillMass P z ∅ = fun d => point (z d) := by funext d; simp [fillMass]
  let : Subsingleton (Finpartition (∅ : Finset D)) :=
    inferInstanceAs (Subsingleton (Finpartition (⊥ : Finset D)))
  let y : Choices (∅ : Finset D) L C := fun j => z j
  have hj : join ∅ (fixedPart z ∅,y) = z := by funext j; simp [join,fixedPart]
  rw [carry,card_empty,pow_zero,one_mul,he,ProductWeights.start,allAt,
    Fintype.sum_subsingleton (fun K : Finpartition (∅ : Finset D) => amountAt P h z K p)
      (Finpartition.empty (Finset D)),amountAt,
    norm_eq,sliceNorm,empty_norm P _ _ y,hj,Real.norm_eq_abs]
  simp [priceFactor]

def base (D : Type*) [Fintype D] (R : ℝ) := 6144 * count D * R

lemma base_ge (D : Type*) [Fintype D] (hr : 1 ≤ R) : 1 ≤ base D R :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (count_ge D)) hr

lemma step_le (D : Type*) [Fintype D] (hp : 2 ≤ p) (hr : 1 ≤ R) :
    2 * stepCost D p R ≤ (base D R)^p := by
  have ht := count_ge D
  have he : 6 * count D ≤ (6 * count D)^p :=
    Real.self_le_rpow_of_one_le (by linarith) (by linarith)
  have hb : base D R = 6 * count D * 1024 * R := by unfold base; ring
  rw [hb,Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (1024 : ℝ)^p)) (by positivity : 0 ≤ R^p))
  unfold stepCost unitCost
  exact le_of_eq (by ring)

end SomeBounds.Decoupling.RowWidth
end
