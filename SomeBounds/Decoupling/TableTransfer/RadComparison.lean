import SomeBounds.Decoupling.TableTransfer.RadSquares

/-!
# A first absolute moment bound for a Rademacher projection
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {A : Type*} [Fintype A]

lemma fourth_aux {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    4*a^2*x^2 ≤ 8*a^3*|x| + x^4 := by
  have he : x^2 = |x|^2 := (sq_abs x).symm
  rcases le_total |x| (2*a) with h|h
  · have hu := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*a^2*|x| by positivity)
    rw [he]
    linarith [show 0 ≤ x^4 by positivity]
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
    (sq_nonneg x)
  rw [sq_abs] at hu
  linarith [show 0 ≤ 8*a^3*|x| by positivity]

lemma energy_nn (v : A → ℝ) : 0 ≤ energy v := sum_nonneg fun _ _ => sq_nonneg _

theorem lower (v : A → ℝ) :
    √(energy v) ≤ 8 * 𝔼 e, |dot v e| := by
  let a := √(energy v)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  obtain ⟨h₂,h₄⟩ := moments univ v
  change (𝔼 e, (dot v e)^2) = energy v at h₂
  change (𝔼 e, (dot v e)^4) ≤ 3 * energy v ^ 2 at h₄
  rcases ha.eq_or_lt with hz | hp
  · change a ≤ _
    rw [← hz]
    exact mul_nonneg (by norm_num) (expect_nonneg fun _ _ => abs_nonneg _)
  have hl := expect_le_expect (s := univ) (fun e _ => fourth_aux ha (dot v e))
  rw [expect_add_distrib,← mul_expect,← mul_expect,h₂] at hl
  have he : energy v = a^2 := (Real.sq_sqrt (energy_nn v)).symm
  rw [he] at hl h₄
  apply le_of_mul_le_mul_left _ (show 0 < a^3 by positivity)
  change a^3 * a ≤ _
  linarith

lemma energy_diff {r : ℝ} (hr : 0 ≤ r) (v w : A → ℝ)
    (hv : energy v ≤ r^2) (hw : energy w ≤ r^2) :
    |energy v - energy w| ≤ 16*r * 𝔼 e, |dot v e - dot w e| := by
  let u := fun i => v i - w i
  let t := fun i => v i + w i
  have he : energy v - energy w = ∑ i, u i * t i := by
    unfold energy
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold u t; ring
  have ht : energy t ≤ (2*r)^2 := by
    have hu : energy t + energy u = 2*energy v + 2*energy w := by
      simp only [energy,← sum_add_distrib,mul_sum]
      exact sum_congr rfl fun i _ => by unfold u t; ring
    linarith [energy_nn u]
  have hsq : (∑ i, u i * t i)^2 ≤ energy u * energy t :=
    sum_mul_sq_le_sq_mul_sq _ _ _
  have hb : |energy v - energy w| ≤ √(energy u) * (2*r) := by
    rw [he]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (energy_nn u)]
    exact hsq.trans (mul_le_mul_of_nonneg_left ht (energy_nn u))
  refine hb.trans ((mul_le_mul_of_nonneg_right (lower u) (by positivity : 0 ≤ 2*r)).trans_eq ?_)
  have hu (e : A → Bool) : dot u e = dot v e - dot w e := by
    simp only [dot,partialSum,u,mul_sub,sum_sub_distrib]
  simp_rw [hu]
  ring

end SomeBounds.Decoupling.FixedRow
end

/-!
# Replace one signed squared length by a signed sum of coordinates
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

open SignContraction
variable {A T : Type*} [Fintype A] [Finite T] [Nonempty T]

def reverse (A : Type*) : (A → Bool) ≃ (A → Bool) where
  toFun e i := !(e i)
  invFun e i := !(e i)
  left_inv e := by ext; simp
  right_inv e := by ext; simp

lemma dot_reverse (v : A → ℝ) (e : A → Bool) : dot v (reverse A e) = -dot v e := by
  unfold dot partialSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases hi : e i <;> simp [reverse,hi,sign]

omit [Nonempty T] in
lemma best_pair (u w : T → ℝ) (j k : T) :
    u j + u k + |w j - w k| ≤
      (⨆ t, u t + w t) + (⨆ t, u t - w t) := by
  have hp (t) : u t + w t ≤ ⨆ s, u s + w s := le_ciSup (f := fun s => u s + w s) (Finite.bddAbove_range _) t
  have hn (t) : u t - w t ≤ ⨆ s, u s - w s := le_ciSup (f := fun s => u s - w s) (Finite.bddAbove_range _) t
  rcases le_total (w k) (w j) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hp j,hn k]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith [hp k,hn j]

theorem replace_one (u : T → ℝ) (v : T → A → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hb : ∀ t, energy (v t) ≤ r^2) (s : Bool) :
    (⨆ t, u t + sign s * energy (v t)) + (⨆ t, u t - sign s * energy (v t)) ≤
      2 * 𝔼 e, (⨆ t, u t + 16*r * dot (v t) e) := by
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun t => u t + sign s * energy (v t))
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun t => u t - sign s * energy (v t))
  rw [← hj,← hk]
  have hs : sign s * (energy (v j) - energy (v k)) ≤
      16*r * 𝔼 e, |dot (v j) e - dot (v k) e| := by
    refine le_trans ?_ (energy_diff hr _ _ (hb j) (hb k))
    cases s
    · rw [sign,ite_eq_right (by decide),neg_one_mul]
      exact neg_le_abs _
    rw [sign,ite_eq_left rfl,one_mul]
    exact le_abs_self _
  let f (e : A → Bool) := ⨆ t, u t + 16*r * dot (v t) e
  have he (e : A → Bool) :
      u j + u k + 16*r * |dot (v j) e - dot (v k) e| ≤ f e + f (reverse A e) := by
    have hw := best_pair u (fun t => 16*r * dot (v t) e) j k
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 16*r)] at hw
    simpa only [f,dot_reverse,mul_neg,← sub_eq_add_neg] using hw
  have h := expect_le_expect (s := univ) fun e _ => he e
  have hi : (𝔼 e, f (reverse A e)) = 𝔼 e, f e := avg_eq (reverse A) f
  simp only [expect_add_distrib,Fintype.expect_const,← mul_expect,hi] at h
  change _ ≤ 2 * 𝔼 e, f e
  linarith only [hs,h]

end SomeBounds.Decoupling.FixedRow
end

/-!
# Resampling one coordinate of a finite uniform product
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {L W : Type*}

variable [Fintype L] [Fintype W] [Nonempty W]

lemma redraw (i : L) (f : (L → W) → ℝ) :
    (𝔼 z : L → W, 𝔼 w, f (Function.update z i w)) = 𝔼 z, f z := by
  have h := avg_eq (ProductWeights.swapAt (A := W) i) (fun p => f p.1)
  rw [← univ_product_univ,Finset.expect_product,Finset.expect_product] at h
  simpa only [Fintype.expect_const,ProductWeights.swapAt,Equiv.coe_fn_mk] using h

lemma paired_average (i : L) (F G : (L → Bool) → (L → W) → ℝ)
    (hle : ∀ e z, F e z + F (toggle i e) z ≤ 2 * 𝔼 w, G e (Function.update z i w)) :
    (𝔼 e, 𝔼 z, F e z) ≤ 𝔼 e, 𝔼 z, G e z := by
  have hu (e) : (𝔼 z, F e z) + (𝔼 z, F (toggle i e) z) ≤ 2 * 𝔼 z, G e z := by
    rw [← expect_add_distrib,← redraw i (G e),mul_expect]
    exact expect_le_expect fun z _ => hle e z
  have hh := expect_le_expect (s := univ) fun e _ => hu e
  rw [expect_add_distrib,← mul_expect,avg_eq (toggle i) (fun e => 𝔼 z, F e z)] at hh
  linarith

end SomeBounds.Decoupling.FixedRow
end

/-!
# Finite vector contraction for the class of squared lengths
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

open SignContraction
variable {L A T : Type*} [Fintype L] [Fintype A] [Finite T] [Nonempty T]
  (v : L → T → A → ℝ) (r : ℝ)

def mix (s : Finset L) (e : L → Bool) (z : L → A → Bool) :=
  ⨆ t, ∑ i, if i ∈ s then sign (e i) * energy (v i t) else 16*r * dot (v i t) (z i)

def vectorWidth := 𝔼 z : L → A → Bool, ⨆ t, ∑ i, dot (v i t) (z i)
def squareWidth := 𝔼 e : L → Bool, ⨆ t, ∑ i, sign (e i) * energy (v i t)

variable {r}

lemma coordinate (hr : 0 ≤ r) (hb : ∀ i t, energy (v i t) ≤ r^2)
    (s : Finset L) (i : L) (hi : i ∉ s) (e : L → Bool) (z : L → A → Bool) :
    mix v r (insert i s) e z + mix v r (insert i s) (toggle i e) z ≤
      2 * 𝔼 w, mix v r s e (Function.update z i w) := by
  let u := fun t => ∑ j ∈ univ.erase i,
      if j ∈ s then sign (e j) * energy (v j t) else 16*r * dot (v j t) (z j)
  have h₁ : mix v r (insert i s) e z = ⨆ t, u t + sign (e i) * energy (v i t) := by
    refine iSup_congr fun t => ?_
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left (mem_insert_self i s)]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1])
  have h₂ : mix v r (insert i s) (toggle i e) z = ⨆ t, u t - sign (e i) * energy (v i t) := by
    have ht : sign (toggle i e i) = -sign (e i) := by
      cases he : e i <;> simp [toggle,he,sign]
    refine iSup_congr fun t => ?_
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left (mem_insert_self i s),ht,neg_mul,
      ← sub_eq_add_neg]
    exact congrArg (· - _) (sum_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1])
  have h₃ (w : A → Bool) : mix v r s e (Function.update z i w) =
      ⨆ t, u t + 16*r * dot (v i t) w := by
    refine iSup_congr fun t => ?_
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_right hi,Function.update_self]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1])
  simp only [h₁,h₂,h₃]
  exact replace_one u (v i) hr (hb i) (e i)

theorem contract_squares (hr : 0 ≤ r) (hb : ∀ i t, energy (v i t) ≤ r^2) :
    squareWidth v ≤ 16*r * vectorWidth v := by
  have le (s : Finset L) :
      (𝔼 e, 𝔼 z, mix v r s e z) ≤ 𝔼 e, 𝔼 z, mix v r ∅ e z := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hi ih => exact (paired_average i _ _ (coordinate v hr hb s i hi)).trans ih
  simpa only [mix,mem_univ,ite_true,notMem_empty,ite_false,Fintype.expect_const,
    ← Finset.mul_sum,← Real.mul_iSup_of_nonneg (by positivity : 0 ≤ 16*r),
    ← Finset.mul_expect,squareWidth,vectorWidth] using le univ

end SomeBounds.Decoupling.FixedRow
end

/-!
# The test chosen from the data can be compared with an independent row
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

open SignContraction
variable {L C T V : Type*} [Fintype L] [Fintype C]
    [AddCommGroup V] [Module ℝ V] (r : Row L C V)

def av (f : (L → C) → ℝ) := ∑ x, r.law x * f x

lemma av_mono {f g : (L → C) → ℝ} (h : ∀ x, f x ≤ g x) : av r f ≤ av r g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (r.law_nn _)

lemma av_const (c : ℝ) : av r (fun _ => c) = c := by
  rw [av,← sum_mul,row_total,one_mul]

lemma av_mul (c : ℝ) (f : (L → C) → ℝ) :
    av r (fun x => c * f x) = c * av r f := by
  simp only [av,mul_left_comm _ c,Finset.mul_sum]

lemma av_add (f g : (L → C) → ℝ) : av r (fun x => f x + g x) = av r f + av r g := by
  simp only [av,mul_add,sum_add_distrib]

lemma av_sub (f g : (L → C) → ℝ) : av r (fun x => f x - g x) = av r f - av r g := by
  simp only [av,mul_sub,sum_sub_distrib]

lemma av_expect {A : Type*} [Fintype A] (f : A → (L → C) → ℝ) :
    av r (fun x => 𝔼 a, f a x) = 𝔼 a, av r (f a) := by
  simp only [av,mul_expect,expect_sum_comm]

lemma av_twins (e : L → Bool) (f : (L → C) → (L → C) → ℝ) :
    av r (fun x => av r (f x)) =
      av r (fun x => av r (fun y => f (twins e (x,y)).1 (twins e (x,y)).2)) := by
  have he := (twins e).sum_comp (fun z : (L → C) × (L → C) =>
    r.law z.1 * r.law z.2 * f z.1 z.2)
  simp only [twins_law,Fintype.sum_prod_type] at he
  simp only [av,Finset.mul_sum,← mul_assoc]
  exact he.symm

variable (g : L → C → T → ℝ)

def score (x : L → C) (t : T) := ∑ i, g i (x i) t
def signedTest (e : L → Bool) (x : L → C) :=
  ⨆ t, ∑ i, sign (e i) * g i (x i) t

lemma av_score (t : T) :
    av r (fun y => score g y t) = ∑ i, ∑ c, r.mass i c * g i c t := by
  have he (i : L) : av r (fun y => g i (y i) t) = ∑ c, r.mass i c * g i c t := by
    change ProductWeights.pair r.mass (fun y => g i (y i) t) = _
    rw [← ScalarSections.redraw r.mass _ i (r.total i)]
    simp only [Function.update_self,pair_const r.mass r.total]
  simp_rw [← he]
  simp only [av,score,Finset.mul_sum]
  rw [sum_comm]

variable [Finite T]

omit [Fintype C] in
lemma swap_score (e : L → Bool) (x y : L → C) (t : T) :
    score g (twins e (x,y)).1 t - score g (twins e (x,y)).2 t ≤
      signedTest g e x + signedTest g (reverse L e) y := by
  have hp : ∑ i, sign (e i) * g i (x i) t ≤ signedTest g e x :=
    le_ciSup (f := fun a => ∑ i, sign (e i) * g i (x i) a) (Finite.bddAbove_range _) t
  have hn : ∑ i, sign (reverse L e i) * g i (y i) t ≤ signedTest g (reverse L e) y :=
    le_ciSup (f := fun a => ∑ i, sign (reverse L e i) * g i (y i) a) (Finite.bddAbove_range _) t
  refine le_trans ?_ (add_le_add hp hn)
  rw [score,score,← sum_sub_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    cases hi : e i <;> simp [twins,hi,reverse,sign,sub_eq_add_neg,add_comm])

end SomeBounds.Decoupling.FixedRow
end

/-!
# Finite symmetrization with a data-dependent choice of test
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {L C T V : Type*} [Fintype L] [Fintype C]
    [AddCommGroup V] [Module ℝ V] (r : Row L C V)

variable (g : L → C → T → ℝ) [Finite T] (choose : (L → C) → T)

lemma signed_excess {b : ℝ} (hb : ∀ t, ∑ i, ∑ c, r.mass i c * g i c t ≤ b)
    (e : L → Bool) :
    av r (fun x => score g x (choose x)) - b ≤
      av r (signedTest g e) + av r (signedTest g (reverse L e)) := by
  let F := fun x y => score g x (choose x) - score g y (choose x)
  have hl (x) : score g x (choose x) - b ≤ av r (F x) := by
    unfold F
    rw [av_sub,av_const,av_score]
    exact sub_le_sub_left (hb _) _
  have he := av_mono r hl
  rw [av_sub,av_const,av_twins r e F] at he
  refine he.trans ?_
  have hu (x : L → C) : av r (fun y => F (twins e (x,y)).1 (twins e (x,y)).2) ≤
      signedTest g e x + av r (signedTest g (reverse L e)) := by
    refine (av_mono r (fun y => swap_score g e x y (choose (twins e (x,y)).1))).trans_eq ?_
    rw [av_add,av_const]
  exact (av_mono r hu).trans_eq (by rw [av_add,av_const])

theorem adaptive {b : ℝ} (hb : ∀ t, ∑ i, ∑ c, r.mass i c * g i c t ≤ b) :
    av r (fun x => score g x (choose x)) ≤ b + 2 * av r (fun x => 𝔼 e, signedTest g e x) := by
  have hl := le_expect univ_nonempty fun e _ => signed_excess r g choose hb e
  rw [expect_add_distrib,avg_eq (reverse L) (fun e => av r (signedTest g e))] at hl
  rw [av_expect r (signedTest g)]
  linarith

variable {A : Type*} [Fintype A] [Nonempty T] (v : L → C → T → A → ℝ)

def seen (x : L → C) := fun i => v i (x i)
def diagonal (v : L → C → T → A → ℝ) (choose : (L → C) → T) (x : L → C) :=
  ∑ i, energy (v i (x i) (choose x))

theorem vector_excess {b R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ t, ∑ i, ∑ c, r.mass i c * energy (v i c t) ≤ b)
    (hc : ∀ i c t, energy (v i c t) ≤ R^2) :
    av r (diagonal v choose) ≤ b + 32*R * av r (fun x => vectorWidth (seen v x)) := by
  refine (adaptive r (fun i c t => energy (v i c t)) choose hb).trans ?_
  have he := av_mono r (fun x => contract_squares (seen v x) hr (fun i t => hc i (x i) t))
  rw [av_mul] at he
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end SomeBounds.Decoupling.FixedRow
end

/-!
# Absorb an expected random size into its second moment
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.FixedRow
open BanachMoments ExplicitRows ProductWeights GeneralMoment BlockTests HigherTails ScalarSections RowWidth

variable {L C T V : Type*} [Fintype L] [Fintype C]
    [AddCommGroup V] [Module ℝ V] (r : Row L C V)

lemma mean_square (M : (L → C) → ℝ) :
    (av r M)^2 ≤ av r (fun x => (M x)^2) := by
  let a := av r M
  have h := av_mono r (f := fun x => 2*a*M x) (g := fun x => M x ^ 2 + a^2)
    (fun x => by linarith [sq_nonneg (M x - a)])
  rw [av_mul,av_add,av_const] at h
  unfold a at h
  linarith

variable {A : Type*} [Fintype A] [Finite T] [Nonempty T]
  (v : L → C → T → A → ℝ) (f : (L → C) → T)

def scaleAt (v : L → C → T → A → ℝ) (x : L → C) (t : T) :=
  √(∑ i, energy (v i (x i) t))

def levelAt (v : L → C → T → A → ℝ) (f : (L → C) → T) (x : L → C) :=
  scaleAt v x (f x)

omit [Fintype C] [Finite T] [Nonempty T] in
lemma level_sq (x : L → C) :
    (levelAt v f x)^2 = diagonal v f x :=
  Real.sq_sqrt (sum_nonneg fun _ _ => energy_nn _)

variable {p b K : ℝ}

lemma solve {m : ℝ} (hb : 0 < b) (hk : 0 ≤ K) (h : m^2 ≤ b^2 + 32*K*b*m) :
    m ≤ (32*K+1)*b := by
  by_contra! he
  have hm : b < m := by linarith [mul_nonneg hk hb.le]
  have hp := mul_lt_mul_of_pos_right he (hb.trans hm)
  linarith [mul_lt_mul_of_pos_left hm hb]

theorem absorb (hb : 0 < b) (hk : 0 ≤ K) (hp : 0 < p)
    (hu : ∀ t, ∑ i, ∑ c, r.mass i c * energy (v i c t) ≤ b^2)
    (hc : ∀ i c t, energy (v i c t) ≤ (b / √p)^2)
    (hw : ∀ x, vectorWidth (seen v x) ≤ K * √p * levelAt v f x) :
    av r (levelAt v f) ≤ (32*K+1)*b := by
  apply solve hb hk
  have h := mean_square r (levelAt v f)
  simp only [level_sq] at h
  refine h.trans ((vector_excess r f v (by positivity) hu hc).trans ?_)
  have he := av_mono r hw
  rw [av_mul] at he
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ 32*(b / √p))).trans_eq ?_)
  have hn : 0 < √p := Real.sqrt_pos.mpr hp
  field_simp

end SomeBounds.Decoupling.FixedRow
end
