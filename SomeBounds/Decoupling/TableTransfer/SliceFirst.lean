import SomeBounds.Decoupling.TableTransfer.ScalarBase

/-!
# Integrating out one sampled row

Replacing a single coordinate of the row by a fresh draw does not
change its law. This kills the off-diagonal terms of a centered sum.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {L C : Type*} [Fintype L] [Fintype C] (w : L → C → ℝ)

lemma redraw (F : (L → C) → ℝ) (i : L) (hw : ∑ a, w i a = 1) :
    pair w (fun x => ∑ a, w i a * F (Function.update x i a)) = pair w F := by
  simpa only [smul_eq_mul,Function.update_eq_self] using replace_weight w i (w i) F hw

lemma pair_const (hw : ∀ i, ∑ a, w i a = 1) (c : ℝ) :
    pair w (fun _ => c) = c := by
  simp only [pair,smul_eq_mul,← Finset.sum_mul,← Fintype.prod_sum,hw,prod_const_one,one_mul]

lemma covariance (hw : ∀ i, ∑ a, w i a = 1) (F : L → C → ℝ)
    (hc : ∀ i, ∑ a, w i a * F i a = 0) (i j : L) :
    pair w (fun x => F i (x i) * F j (x j)) =
      if j = i then ∑ a, w i a * F i a ^ 2 else 0 := by
  rw [← redraw _ _ i (hw i)]
  by_cases he : j = i
  · subst j
    simp only [Function.update_self,↓reduceIte,← sq,pair_const w hw]
  simp only [Function.update_self,Function.update_of_ne he,he,↓reduceIte,← mul_assoc,
    ← Finset.sum_mul,hc,zero_mul,pair_const w hw]

theorem centered_square (hw : ∀ i, ∑ a, w i a = 1) (F : L → C → ℝ)
    (hc : ∀ i, ∑ a, w i a * F i a = 0) :
    pair w (fun x => (∑ i, F i (x i)) ^ 2) = ∑ i, ∑ a, w i a * F i a ^ 2 := by
  calc
    _ = ∑ i, ∑ j, pair w (fun x => F i (x i) * F j (x j)) := by
      simp only [pair,smul_eq_mul,sq,Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := (univ : Finset (L → C)))]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [covariance w hw F hc,Finset.sum_ite_eq',mem_univ,ite_true]


end SomeBounds.Decoupling.ScalarSections
end

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

def Canonical := ∀ d i z, ∑ c, P.mass d i c * h (Function.update z d (i,c)) = 0

def fillMass (I : Finset D) (j : D) : L × C → ℝ :=
  if j ∈ I then branch P j else point (z j)

def square (I : Finset D) := pair (fillMass P z I) (fun x => h x ^ 2)

variable {I : Finset D} {d : D}

omit [Fintype D] [Fintype L] in
lemma fresh_mass (I : Finset D) (d : D) :
    Function.update (fillMass P z I) d (branch P d) = fillMass P z (insert d I) := by
  funext j
  by_cases hj : j = d <;> simp [fillMass,hj]

omit [Fintype D] in
lemma fresh_total (hd : d ∉ I) : ∑ a, fillMass P z I d a = 1 := by
  simp only [fillMass,hd,↓reduceIte,point]
  rw [sum_eq_single (z d)]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

omit [Fintype D] in
lemma one_square (d : D) (hc : (P.row d).centered h) :
    pair (P.mass d) (fun x => (((P.row (E := ℝ) d).sumMap x h) z) ^ 2) =
      ∑ a, branch P d a * h (Function.update z d a) ^ 2 := by
  simp only [Row.sumMap,LinearMap.sum_apply,Finset.sum_apply,Fintype.sum_prod_type]
  exact centered_square (P.mass d) (P.total d) (fun i c => h (Function.update z d (i,c)))
    (fun i => by
      have ht := congrFun (hc i) z
      rw [Finset.sum_apply] at ht
      exact ht)

theorem average_square (hc : (P.row d).centered h) (hd : d ∉ I) :
    (∑ x, rowLaw P d x * square P ((P.row (E := ℝ) d).sumMap x h) z I) =
      square P h z (insert d I) := by
  have hf := replace_weight (fillMass P z I) d (branch P d) (fun y => h y ^ 2)
    (fresh_total P z hd)
  rw [fresh_mass P z I d] at hf
  refine Eq.trans ?_ hf
  simp only [square,pair,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm (rowLaw P d _) (∏ j, fillMass P z I j (y j)),← Finset.mul_sum]
  have he := one_square P h y d hc
  simp only [pair,smul_eq_mul] at he
  exact congrArg (fun a => (∏ j, fillMass P z I j (y j)) * a) he

end SomeBounds.Decoupling.ScalarSections
end

/-!
# Read a product pairing on a section

Keep one label and code outside the chosen set of coordinates.
Summing over the whole array with point masses outside reduces
to the sum over just the chosen coordinates.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable (I : Finset D)

def fixedPart (z : D → L × C) (I : Finset D) : Outside I L C := fun j => z j.val

def restrictPair (I : Finset D) (z : D → L × C) (w : D → L × C → ℝ) (j : D) :=
  if j ∈ I then w j else point (z j)

omit [Fintype L] [Fintype C] in
lemma weight_factor (w : D → L × C → ℝ) (x : Outside I L C) (y : Choices I L C) :
    (∏ j, restrictPair I z w j (join I (x,y) j)) =
      (∏ j : {j // j ∉ I}, point (z j.val) (x j)) * ∏ j : I, w j.val (y j) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j ∈ I),mul_comm]
  apply congrArg₂ (· * ·)
  · refine prod_congr (by ext; simp) fun j _ => ?_
    simp [restrictPair,j.property,outer]
  refine prod_congr (by ext; simp) fun j _ => ?_
  simp [restrictPair,j.property,BlockTests.inner]

theorem restricted (w : D → L × C → ℝ) (H : ArraySpace D L C ℝ) :
    pair (restrictPair I z w) H =
      ∑ y : Choices I L C, (∏ j, w j.val (y j)) * H (join I (fixedPart z I,y)) := by
  unfold pair
  rw [← (join I).sum_comp (fun a => (∏ j, restrictPair I z w j (a j)) • H a),
    Fintype.sum_prod_type]
  simp only [weight_factor,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [sum_eq_single (fixedPart z I)]
  · simp only [fixedPart,point,↓reduceIte,prod_const_one,one_mul]
  · intro x _ hx
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    have hh : x j ≠ z j.val := hj
    rw [prod_eq_zero (mem_univ j) (by simp [point,hh]),zero_mul]
  · simp

theorem square_energy :
    square P h z I = energy P I (fun y => h (join I (fixedPart z I,y))) := by
  exact restricted z I (branch P) (fun x => h x ^ 2)

lemma square_nn : 0 ≤ square P h z I := by
  rw [square_energy]
  exact energy_nn _ _

def rowTest (f : ProductWeights.Tests P) (d : D) (a : L × C) := f.val d a.1 a.2

omit [Fintype D] in
lemma rowTest_unit (f : ProductWeights.Tests P) (d : D) :
    ∑ a, branch P d a * rowTest P f d a ^ 2 ≤ 1 := by
  rw [Fintype.sum_prod_type]
  exact f.property d

theorem tested_pair (ws : List D) (f : ProductWeights.Tests P) :
    pair (coeff P z ws f) h =
      ∑ y : Choices ws.toFinset L C, weight P ws.toFinset y *
        h (join ws.toFinset (fixedPart z ws.toFinset,y)) *
        ∏ j : ws.toFinset, rowTest P f j.val (y j) := by
  have hc : coeff P z ws f = restrictPair ws.toFinset z (fun j => tilt P j (f.val j)) := by
    funext j
    simp [coeff,restrictPair]
  rw [hc,restricted]
  refine sum_congr rfl fun y _ => ?_
  simp only [tilt,prod_mul_distrib,BlockTests.weight,rowTest]
  exact mul_right_comm _ _ _

end SomeBounds.Decoupling.ScalarSections
end

/-!
# The term with no sampled rows

One test for each slot yields an admissible tensor on every
partition. Grouping the tests within a block multiplies their
squared norms. The singleton partition keeps every power of p.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

variable {I : Finset D} (J : Finpartition I)

def grouped (f : ProductWeights.Tests P) (B : J.parts) (x : Choices B.val L C) :=
  ∏ j : B.val, rowTest P f j.val (x j)

omit [Fintype D] in
lemma grouped_unit (f : ProductWeights.Tests P) : grouped P J f ∈ BlockTests.unit P J := by
  intro B
  simp only [grouped,BlockTests.weight,← prod_pow,← prod_mul_distrib]
  have he := Fintype.prod_sum (fun (j : B.val) (a : L × C) =>
    P.mass j.val a.1 a.2 * rowTest P f j.val a ^ 2)
  refine le_trans ?_ (le_trans he.symm.le ?_)
  · exact le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)
  exact prod_le_one₀ (fun j _ => sum_nonneg fun a _ =>
    mul_nonneg (P.pos _ _ _) (sq_nonneg _)) (fun j _ => rowTest_unit P f j.val)

omit [Fintype D] in
lemma grouped_tensor (f : ProductWeights.Tests P) (y : Choices I L C) :
    tensor J (grouped P J f) y = ∏ j : I, rowTest P f j.val (y j) := by
  unfold tensor grouped
  rw [← Fintype.prod_sigma']
  exact (Equiv.prod_comp J.equivSigmaParts.symm
    (fun j : I => rowTest P f j.val (y j))).trans rfl

theorem no_mean (ws : List D) (K : Finpartition ws.toFinset) :
    tested (family P z ws) h ≤ sliceNorm P K h (fixedPart z ws.toFinset) := by
  rw [peak_nil P z ws (fun j _ => (z j).2),peak]
  refine ciSup_le fun f => ?_
  have he : factors P z ws [] (fun j _ => (z j).2) f = coeff P z ws f := by
    funext j
    simp [factors]
  rw [he,Real.norm_eq_abs,tested_pair]
  have ht := test_le P K (fun y => h (join ws.toFinset (fixedPart z ws.toFinset,y)))
    (grouped_unit P K f)
  simp only [pairing,grouped_tensor] at ht
  exact ht

theorem tested_energy (ws : List D) :
    tested (family P z ws) h ≤ √(square P h z ws.toFinset) := by
  rw [square_energy]
  exact (no_mean P h z ws ⊥).trans (operator_le _ _ _)

end SomeBounds.Decoupling.ScalarSections
end

/-!
# Mean over rows bounded by the square integral

Conditional centering lets us sum squares exactly one row at a time.
Averages of the square roots are bounded by the square root after
averaging. No factor depending on the number of observations enters.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ScalarSections
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails

lemma average_root {A : Type*} [Fintype A] (w F : A → ℝ) (hn : ∀ a, 0 ≤ w a)
    (ht : ∑ a, w a = 1) (hf : ∀ a, 0 ≤ F a) :
    (∑ a, w a * √(F a)) ≤ √(∑ a, w a * F a) := by
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := w) (g := fun a => w a * F a) (fun a _ => hn a)
    (fun a _ => mul_nonneg (hn a) (hf a)) (fun a _ => ?_)) ?_
  · rw [mul_pow,Real.sq_sqrt (hf a),sq,mul_assoc]
  rw [ht,one_mul]

variable {D L C : Type*} [Fintype D] [Fintype L] [Fintype C]
  (P : Marginals D L C) (h : ArraySpace D L C ℝ) (z : D → L × C)

def active (ms ws : List D) := ms.toFinset ∪ ws.toFinset

variable {ms ws : List D}

lemma main_square (hm : ms.Nodup) (hw : ∀ d ∈ ms, d ∉ ws)
    (hc : ∀ d ∈ ms, (P.row d).centered h) :
    integrated (ms.map P.row) (family P z ws) h ≤ √(square P h z (active ms ws)) := by
  induction ms generalizing h with
  | nil =>
    rw [List.map_nil,integrated]
    simpa [active] using tested_energy P h z ws
  | cons d ds ih =>
    obtain ⟨hd,ht⟩ := List.nodup_cons.mp hm
    have ho : d ∉ active ds ws := by simp [active,hd,hw d List.mem_cons_self]
    have he : active (d :: ds) ws = insert d (active ds ws) := by
      simp [active,insert_union]
    rw [List.map_cons,integrated,he,← average_square P h z (hc d List.mem_cons_self) ho]
    refine le_trans ?_ (average_root (P.row (E := ℝ) d).law
      (fun x => square P ((P.row (E := ℝ) d).sumMap x h) z (active ds ws))
      (P.row (E := ℝ) d).law_nn (P.row (E := ℝ) d).total_law (fun _ => square_nn _ _ _ _))
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (ih _ ht (fun j hj => hw _ (List.mem_cons_of_mem _ hj)) ?_) ((P.row (E := ℝ) d).law_nn _)
    intro j hj
    have hjd : j ≠ d := fun e => hd (e ▸ hj)
    exact (distinct P hjd).preserves (hc j (List.mem_cons_of_mem _ hj)) x

lemma value_energy (hm : ms.Nodup) (hw : ∀ d ∈ ms, d ∉ ws) (hc : Canonical P h) :
    value P h ms ws z ≤ √(square P h z (active ms ws)) := by
  rw [value,← integrated_peak P z h hm hw]
  exact main_square P h z hm hw fun d _ => centering P (hc d)

theorem value_nn (ms ws : List D) : 0 ≤ value P h ms ws z := by
  rw [value_rows]
  exact sum_nonneg fun x _ => mul_nonneg
    (prod_nonneg fun j _ => prod_nonneg fun i _ => P.pos _ _ _)
    (Real.iSup_nonneg fun _ => norm_nonneg _)

lemma value_pure (ws : List D) :
    value P h [] ws z ≤ sliceNorm P (⊥ : Finpartition ws.toFinset) h
      (fixedPart z ws.toFinset) := by
  rw [value,ExplicitRows.total_nil,← peak_nil]
  exact no_mean P h z ws ⊥

end SomeBounds.Decoupling.ScalarSections
end
