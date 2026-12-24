module

public import SomeBounds.Decoupling.Hoeffding
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Which orders survive partial randomization?

The signed positions are R and the active positions of a kernel
projection are J. Retain positive observations and resample the others.
The indicator of survival is the product of the gates on J.
-/
open Finset
open scoped Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Partial

variable {I : Type*} [Fintype I]

def sign (b : Bool) : ℝ := if b then 1 else -1
def gate (b : Bool) : ℝ := if b then 1 else 0

def mask (R J : Finset I) (e : I → Bool) : ℝ :=
  (∏ i ∈ R, sign (e i)) * ∏ i ∈ J, gate (e i)

def avg (f : (I → Bool) → ℝ) := (Fintype.card (I → Bool) : ℝ)⁻¹ * ∑ e, f e

omit [Fintype I] in
private lemma local_factor (R J : Finset I) (i : I) :
    (∑ b : Bool, ((if i ∈ R then sign b else 1) * (if i ∈ J then gate b else 1)) / 2) =
      if i ∈ J then (2 : ℝ)⁻¹ else if i ∈ R then 0 else 1 := by
  by_cases h : i ∈ R <;> by_cases g : i ∈ J <;> norm_num [sign, gate, h, g]

lemma survival (R J : Finset I) :
    avg (mask R J) = if R ⊆ J then ((2 : ℝ)⁻¹)^J.card else 0 := by
  let w (i : I) (b : Bool) := ((if i ∈ R then sign b else 1) * (if i ∈ J then gate b else 1)) / 2
  have he : avg (mask R J) = ∏ i, ∑ b, w i b := by
    rw [Fintype.prod_sum]
    simp only [avg, w, prod_mul_distrib, prod_ite_mem, univ_inter,
      prod_const, card_univ, mask, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_inv_mul, inv_pow, ← mul_sum]
  rw [he]
  simp only [w, local_factor]
  by_cases hs : R ⊆ J
  · have ht (i : I) :
        (if i ∈ J then (2 : ℝ)⁻¹ else if i ∈ R then 0 else 1) =
        if i ∈ J then (2 : ℝ)⁻¹ else 1 := by
      by_cases hj : i ∈ J
      · simp [hj]
      simp [hj, mt (@hs i) hj]
    simp only [ht, prod_ite_mem, univ_inter, prod_const, ite_eq_left hs]
  · obtain ⟨i,hi,hj⟩ := not_subset.mp hs
    rw [ite_eq_right hs]
    exact prod_eq_zero (mem_univ i) (by simp [hi,hj])

/-- The signs are attached to observation labels. The labels in any
one tuple are distinct, even if several tuples share signs. -/
theorem tuple_survival {m : ℕ} (R J : Finset (Fin m)) (i : Fin m ↪ I) :
    avg (mask (R.map i) (J.map i)) =
      if R ⊆ J then ((2 : ℝ)⁻¹)^J.card else 0 := by
  simp only [survival, map_subset_map, card_map]

def multiplier (m k r : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹)^k * ((k.choose r : ℝ) / m.choose r)

theorem multiplier_pos {m k r : ℕ} (hr : r ≤ k) (hk : k ≤ m) :
    0 < multiplier m k r := by
  have h := Nat.choose_pos hr
  have ht := Nat.choose_pos (hr.trans hk)
  unfold multiplier
  positivity

/-- The fraction of k-element sets containing all r signed slots,
times the survival probability on the k active observations. -/
theorem level {m k : ℕ} (R : Finset (Fin m)) (hr : R.card ≤ k) (hk : k ≤ m) :
    (∑ J ∈ univ.powersetCard k, avg (mask R J)) =
      multiplier m k R.card * m.choose k := by
  have hf (J : Finset (Fin m)) (hJ : J ∈ univ.powersetCard k) :
      avg (mask R J) = if R ⊆ J then ((2 : ℝ)⁻¹)^k else 0 := by
    by_cases h : R ⊆ J <;> simp [survival, h, (mem_powersetCard.mp hJ).2]
  rw [sum_congr rfl hf, ← sum_filter, sum_const,
    card_filter_powersetCard_subset _ _ _ (subset_univ R) hr, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h : (m.choose k : ℝ) * k.choose R.card =
      m.choose R.card * ((m - R.card).choose (k - R.card) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := m) hr
  have hpos : 0 < (m.choose R.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (hr.trans hk)
  unfold multiplier
  field_simp
  linear_combination -h

variable {m : ℕ}

def onLevel (k : ℕ) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ) :=
  ∑ J ∈ univ.powersetCard k, ∑ i, F J i

def retained (R : Finset (Fin m)) (k : ℕ) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ)
    (e : I → Bool) :=
  ∑ J ∈ univ.powersetCard k, ∑ i, mask (R.map i) (J.map i) e * F J i

private lemma avg_sum {A : Type*} (s : Finset A) (f : A → (I → Bool) → ℝ) :
    avg (fun e => ∑ a ∈ s, f a e) = ∑ a ∈ s, avg (f a) := by
  unfold avg
  rw [sum_comm, mul_sum]

theorem average_level {k : ℕ} (R : Finset (Fin m)) (hr : R.card ≤ k) (hk : k ≤ m)
    (F : Finset (Fin m) → (Fin m ↪ I) → ℝ) (u : ℝ)
    (hs : ∀ J : Finset (Fin m), J.card = k → (∑ i, F J i) = u) :
    avg (retained R k F) = multiplier m k R.card * onLevel k F := by
  have h (J : Finset (Fin m)) (i : Fin m ↪ I) :
      avg (fun e => mask (R.map i) (J.map i) e * F J i) = avg (mask R J) * F J i := by
    have he : avg (mask (R.map i) (J.map i)) = avg (mask R J) := by
      by_cases h : R ⊆ J <;> simp [survival, h]
    rw [← he]
    unfold avg
    rw [← sum_mul, mul_assoc]
  have hu (J : Finset (Fin m)) (hJ : J ∈ univ.powersetCard k) :
      ∑ i, F J i = u := hs J (mem_powersetCard.mp hJ).2
  unfold retained onLevel
  simp_rw [avg_sum, h, ← mul_sum]
  rw [sum_congr rfl (fun J hj => congrArg (avg (mask R J) * ·) (hu J hj)),
    ← sum_mul, level R hr hk, sum_congr rfl hu, sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Use m+1 distinct retention probabilities in the unit interval. -/
def grid (a : Fin (m+1)) : ℝ := (a.val : ℝ) / ((m : ℝ) + 1)

theorem grid_mem (a : Fin (m+1)) : grid a ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (a.val : ℝ) < (m : ℝ) + 1 := by exact_mod_cast a.isLt
  exact ⟨by unfold grid; positivity, (div_le_one (by positivity : (0:ℝ) < m + 1)).mpr h.le⟩

private lemma grid_inj : Function.Injective (grid (m := m)) := by
  intro i j h
  unfold grid at h
  have he : (i.val : ℝ) = j.val := (div_left_inj₀ (by positivity : (m:ℝ)+1 ≠ 0)).mp h
  exact Fin.ext (by exact_mod_cast he)

def coeff (k a : Fin (m+1)) : ℝ := (Matrix.vandermonde grid)⁻¹ k a

theorem coefficient (j k : Fin (m+1)) :
    (∑ a, coeff j a * (grid a)^k.val) = if j = k then 1 else 0 := by
  have hc := Matrix.nonsing_inv_mul (Matrix.vandermonde (grid (m := m)))
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr grid_inj))
  have he := congrArg (fun M => M j k) hc
  simpa only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply, coeff] using he

/-- A table of order contributions is recovered by inverting the
matrix of powers of the m+1 retention probabilities. -/
theorem extract_order (u : Fin (m+1) → ℝ) (j : Fin (m+1)) :
    (∑ a, coeff j a * ∑ k, grid a ^ k.val * u k) = u j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, coefficient]

variable {C : Type*} [Fintype C]

def tableCoeff (j a : C → Fin (m+1)) := ∏ c, coeff (j c) (a c)
def power (a k : C → Fin (m+1)) := ∏ c, grid (a c) ^ (k c).val

theorem table_identity (j k : C → Fin (m+1)) :
    (∑ a, tableCoeff j a * power a k) = if j = k then 1 else 0 := by
  simp only [tableCoeff, power, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c a => coeff (j c) a * grid a ^ (k c).val)]
  simp only [coefficient, prod_ite_zero, prod_const_one, mem_univ, true_implies, funext_iff]

theorem extract_colors (u : (C → Fin (m+1)) → ℝ) (j : C → Fin (m+1)) :
    (∑ a, tableCoeff j a * ∑ k, power a k * u k) = u j := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp [← sum_mul, table_identity]

def recoveryWeight (r : ℕ) (a : Fin (m+1)) : ℝ :=
  ∑ k : Fin (m+1), (multiplier m k.val r)⁻¹ * coeff k a

def thinning (R : Finset (Fin m)) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ)
    (a : Fin (m+1)) (e : I → Bool) : ℝ :=
  ∑ k : Fin (m+1), grid a ^ k.val * retained R k.val F e

private lemma thinning_mean (R : Finset (Fin m)) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ)
    (a : Fin (m+1)) :
    avg (thinning R F a) = ∑ k : Fin (m+1), grid a ^ k.val * avg (retained R k.val F) := by
  unfold thinning
  rw [avg_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold avg
  rw [← mul_sum, mul_left_comm]

/-- For a symmetric kernel each k-slot set has the same total over the
ordered tuples. If the orders below r vanish, a fixed linear combination
of signed averages recovers the entire unweighted sum. -/
theorem recover (R : Finset (Fin m)) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ)
    (hs : ∀ k : Fin (m+1), ∃ u : ℝ, ∀ J : Finset (Fin m),
      J.card = k.val → (∑ i, F J i) = u)
    (hz : ∀ J : Finset (Fin m), J.card < R.card → ∀ i, F J i = 0) :
    (∑ a, recoveryWeight R.card a * avg (thinning R F a)) =
      ∑ J, ∑ i, F J i := by
  have he (k : Fin (m+1)) :
      (multiplier m k.val R.card)⁻¹ * avg (retained R k.val F) = onLevel k.val F := by
    rcases lt_or_ge k.val R.card with hr | hr
    · have hu : onLevel k.val F = 0 := by
        refine sum_eq_zero fun J hJ => sum_eq_zero fun i _ => ?_
        exact hz J (by rw [(mem_powersetCard.mp hJ).2]; exact hr) i
      simp [hu, multiplier, Nat.choose_eq_zero_of_lt hr]
    obtain ⟨u,hu⟩ := hs k
    have hk := Nat.le_of_lt_succ k.isLt
    rw [average_level R hr hk F u hu, inv_mul_cancel_left₀ (multiplier_pos hr hk).ne']
  have hv (k : Fin (m+1)) :
      (∑ a, coeff k a * avg (thinning R F a)) = avg (retained R k.val F) := by
    simp_rw [thinning_mean]
    exact extract_order (fun l => avg (retained R l.val F)) k
  unfold recoveryWeight
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, hv, he]
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun k => onLevel k F) (m+1)

/-- A simultaneous relabeling of the active slots and the entries of
the tuple leaves a projection of a symmetric kernel unchanged. -/
theorem symmetric_recovery (R : Finset (Fin m)) (F : Finset (Fin m) → (Fin m ↪ I) → ℝ)
    (hs : ∀ (p : Equiv.Perm (Fin m)) J i, F (J.map p.toEmbedding) i =
      F J (p.toEmbedding.trans i))
    (hz : ∀ J : Finset (Fin m), J.card < R.card → ∀ i, F J i = 0) :
    (∑ a, recoveryWeight R.card a * avg (thinning R F a)) =
      ∑ J, ∑ i, F J i := by
  refine recover R F (fun k => ?_) hz
  have hk : k.val ≤ (univ : Finset (Fin m)).card := by simpa using Nat.le_of_lt_succ k.isLt
  obtain ⟨s,_,h⟩ := exists_subset_card_eq hk
  refine ⟨∑ i, F s i, fun J hJ => ?_⟩
  obtain ⟨p,rfl⟩ := Equiv.Perm.exists_map_finset_eq s J (h.trans hJ.symm)
  exact Fintype.sum_equiv (p.symm.embeddingCongr (Equiv.refl I)) _ _ (fun i => hs p s i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluations after thinning can take values in any real normed space,
in particular in a space of random vectors with the Lᵖ norm. -/
def evaluate (u : (C → Fin (m+1)) → E) (a : C → Fin (m+1)) :=
  ∑ k, power a k • u k

theorem vector_identity (u : (C → Fin (m+1)) → E) (j : C → Fin (m+1)) :
    (∑ a, tableCoeff j a • evaluate u a) = u j := by
  simp only [evaluate, smul_sum, smul_smul]
  rw [sum_comm]
  simp [← sum_smul, table_identity]

def colorConstant (C : Type*) [Fintype C] (m : ℕ) :=
  ∑ j : C → Fin (m+1), ∑ a, |tableCoeff j a|

/-- Multiplying each color group by a coefficient in the unit interval
in absolute value costs a constant independent of the sample size. -/
theorem color_bound (u : (C → Fin (m+1)) → E) (b : (C → Fin (m+1)) → ℝ)
    (hb : ∀ j, |b j| ≤ 1) {L : ℝ} (h : ∀ a, ‖evaluate u a‖ ≤ L) :
    ‖∑ j, b j • u j‖ ≤ colorConstant C m * L := by
  unfold colorConstant
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, sum_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans ?_
  rw [← vector_identity u j]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)

end SomeBounds.Decoupling.Partial

end

/-!
## Bounding the original process by the partially signed process

Retain a positive observation with a prescribed probability and replace
every other observation independently. Each projection receives the
corresponding power of that probability. The finite inversion above
recovers the sum, and Jensen bounds its moment.
-/
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical
@[expose] public noncomputable section
namespace SomeBounds.Decoupling.Partial
open Hoeffding

variable {m : ℕ} {I S : Type*} [Fintype I] [MeasurableSpace S]
variable {ν : Measure S} [IsProbabilityMeasure ν]

def projection (ν : Measure S) (h : (Fin m → S) → ℝ) (x : I → S)
    (J : Finset (Fin m)) (i : Fin m ↪ I) := part ν J h (x ∘ i)

omit [Fintype I] in
lemma projection_equivariant {h : (Fin m → S) → ℝ}
    (hs : ∀ x (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x)
    (x : I → S) (p : Equiv.Perm (Fin m)) (J : Finset (Fin m)) (i : Fin m ↪ I) :
    projection ν h x (J.map p.toEmbedding) i = projection ν h x J (p.toEmbedding.trans i) := by
  unfold projection part
  rw [Hoeffding.difference_map]
  refine sum_congr rfl fun t _ => congrArg (_ * ·) ?_
  let z := x ∘ i
  change average ν (t.map p.toEmbedding) h z = average ν t h (z ∘ p)
  unfold Hoeffding.average
  rw [← Hoeffding.perm_integral (ν := ν) p (fun y => h (mix t (z ∘ p) y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have he : mix t (z ∘ p) (y ∘ p) = mix (t.map p.toEmbedding) z y ∘ p := by
    funext j
    have hi : p j ∈ t.map p.toEmbedding ↔ j ∈ t := mem_map' _
    simp only [Function.comp_apply, mix, hi]
  simp only [he, hs]

def degenerate (ν : Measure S) (r : ℕ) (h : (Fin m → S) → ℝ) :=
  ∀ t : Finset (Fin m), t.card < r → ∀ᵐ z ∂law (Fin m) ν, average ν t h z = 0

lemma projection_zero {r : ℕ} {h : (Fin m → S) → ℝ} (hz : degenerate ν r h) :
    ∀ᵐ x ∂law I ν, ∀ J : Finset (Fin m), J.card < r → ∀ i, projection ν h x J i = 0 := by
  have hgood : ∀ᵐ z ∂law (Fin m) ν, ∀ t : Finset (Fin m), t.card < r → average ν t h z = 0 :=
    ae_all_iff.mpr fun t => ae_all_iff.mpr fun ht => hz t ht
  have hi := ae_all_iff.mpr (fun i : Fin m ↪ I =>
    (Hoeffding.tuple_law (ν := ν) i).quasiMeasurePreserving.ae hgood)
  filter_upwards [hi] with x hx
  intro J hJ i
  unfold projection part difference
  exact sum_eq_zero fun t ht => mul_eq_zero_of_right _
    (hx i t (lt_of_le_of_lt (card_le_card (mem_powerset.mp ht)) hJ))

def U (h : (Fin m → S) → ℝ) (x : I → S) := ∑ i : Fin m ↪ I, h (x ∘ i)

theorem projection_identity (R : Finset (Fin m)) {h : (Fin m → S) → ℝ}
    (hs : ∀ x (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x)
    (hz : degenerate ν R.card h) :
    ∀ᵐ x ∂law I ν, (∑ a, recoveryWeight R.card a *
      avg (thinning R (projection ν h x) a)) = U h x := by
  filter_upwards [projection_zero (I := I) hz] with x hx
  rw [symmetric_recovery R _ (projection_equivariant hs x) hx, sum_comm]
  exact sum_congr rfl fun i _ => reconstruct h (x ∘ i)

def coin (t : ℝ) (b : Bool) := if b then t else 1-t

def mass (t : ℝ) (w : I → Bool) := ∏ i, coin t (w i)

def keep (e w : I → Bool) : Finset I := univ.filter fun i => e i ∧ w i

lemma mass_nonneg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : I → Bool) : 0 ≤ mass t w := by
  apply prod_nonneg
  intro i _
  unfold coin
  split
  · exact ht.1
  · exact sub_nonneg.mpr ht.2

theorem mass_sum (t : ℝ) : (∑ w : I → Bool, mass t w) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun _ : I => coin t)]
  simp [coin]

private lemma bernoulli (t : ℝ) (A : Finset I) :
    (∑ w : I → Bool, mass t w * ∏ i ∈ A, gate (w i)) = t^A.card := by
  let v (i : I) (b : Bool) := coin t b * if i ∈ A then gate b else 1
  have h1 (i : I) : (∑ b, v i b) = if i ∈ A then t else 1 := by
    by_cases hi : i ∈ A <;> simp [v, coin, gate, hi]
  have h2 (w : I → Bool) : (∏ i, v i (w i)) = mass t w * ∏ i ∈ A, gate (w i) := by
    simp only [v, mass, prod_mul_distrib, prod_ite_mem, univ_inter]
  simp_rw [← h2]
  rw [← Fintype.prod_sum v]
  simp only [h1, prod_ite_mem, univ_inter, prod_const]

private lemma joint_gate (A : Finset I) (e w : I → Bool) :
    (∏ i ∈ A, gate (e i)) * (∏ i ∈ A, gate (w i)) = if A ⊆ keep e w then (1 : ℝ) else 0 := by
  rw [← prod_mul_distrib]
  have h (i : I) : gate (e i) * gate (w i) = if i ∈ keep e w then (1 : ℝ) else 0 := by
    by_cases he : e i <;> by_cases hw : w i <;> simp [he, hw, keep, gate]
  simp only [h, prod_ite_zero, prod_const_one, subset_iff]

lemma retention (t : ℝ) (A : Finset I) (e : I → Bool) :
    (∑ w, mass t w * if A ⊆ keep e w then 1 else 0) =
      t^A.card * ∏ i ∈ A, gate (e i) := by
  simp_rw [← joint_gate, ← bernoulli t A, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

def slots (s : Finset I) (i : Fin m ↪ I) := univ.filter fun j => i j ∈ s

omit [Fintype I] in
private lemma in_slots (s : Finset I) (i : Fin m ↪ I) (J : Finset (Fin m)) :
    J ⊆ slots s i ↔ J.map i ⊆ s := by
  simp [slots, subset_iff]

omit [IsProbabilityMeasure ν] [Fintype I] in
lemma subset_sum (s : Finset I) (i : Fin m ↪ I) (h : (Fin m → S) → ℝ) (x : I → S) :
    Hoeffding.average ν (slots s i) h (x ∘ i) =
      ∑ J : Finset (Fin m), (if J.map i ⊆ s then (1:ℝ) else 0) * projection ν h x J i := by
  have he (J : Finset (Fin m)) :
      (if J.map i ⊆ s then (1:ℝ) else 0) * projection ν h x J i =
      if J ∈ (slots s i).powerset then projection ν h x J i else 0 := by
    by_cases hj : J.map i ⊆ s <;> simp [in_slots,hj]
  simp_rw [he, ← sum_filter]
  have hset : univ.filter (fun J => J ∈ (slots s i).powerset) = (slots s i).powerset := by ext; simp
  rw [hset]
  exact (inversion (slots s i) (fun J => Hoeffding.average ν J h (x ∘ i))).symm

def signedAverage (ν : Measure S) (R : Finset (Fin m)) (h : (Fin m → S) → ℝ)
    (x : I → S) (e w : I → Bool) :=
  ∑ i : Fin m ↪ I, (∏ l ∈ R.map i, sign (e l)) *
    Hoeffding.average ν (slots (keep e w) i) h (x ∘ i)

omit [IsProbabilityMeasure ν] in
lemma resampling_formula (R : Finset (Fin m)) (h : (Fin m → S) → ℝ) (x : I → S)
    (a : Fin (m+1)) (e : I → Bool) :
    thinning R (projection ν h x) a e =
      ∑ w, mass (grid a) w * signedAverage ν R h x e w := by
  let G := projection ν h x
  let L := fun (J : Finset (Fin m)) (i : Fin m ↪ I) =>
    grid a ^ J.card * (mask (R.map i) (J.map i) e * G J i)
  have hleft : thinning R G a e = ∑ J, ∑ i, L J i := by
    rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    unfold retained
    rw [mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    simp only [L, (mem_powersetCard.mp hJ).2, mul_sum]
  rw [hleft, sum_comm]
  unfold signedAverage
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [subset_sum, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have he := retention (grid a) (J.map i) e
  rw [card_map] at he
  unfold L mask G
  conv_lhs => rw [show ∀ b c d : ℝ, grid a ^ J.card * (b * c * d) =
    (grid a ^ J.card * c) * (b * d) from by intros; ring, ← he, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- Coupled sum with signs on the slots in R. -/
def randomized (R : Finset (Fin m)) (h : (Fin m → S) → ℝ) (e : I → Bool) (x : I → S) :=
  ∑ i : Fin m ↪ I, (∏ l ∈ R.map i, sign (e l)) * h (x ∘ i)

private lemma pull {g : (Fin m → S) → ℝ} (i : Fin m ↪ I)
    (hg : Integrable g (law (Fin m) ν)) :
    (∫ x, g (x ∘ i) ∂law I ν) = ∫ z, g z ∂law (Fin m) ν := by
  have he := Hoeffding.tuple_law (ν := ν) i
  rw [← integral_map he.measurable.aemeasurable (he.map_eq.symm ▸ hg.aestronglyMeasurable), he.map_eq]

omit [MeasurableSpace S] [Fintype I] in
lemma slot_mix (s : Finset I) (i : Fin m ↪ I) (x y : I → S) :
    mix s x y ∘ i = mix (slots s i) (x ∘ i) (y ∘ i) := by
  ext j
  simp [slots, mix]

theorem conditional_average (R : Finset (Fin m)) {h : (Fin m → S) → ℝ}
    (hi : Integrable h (law (Fin m) ν)) (e w : I → Bool) :
    ∀ᵐ x ∂law I ν, signedAverage ν R h x e w =
      ∫ y, randomized R h e (mix (keep e w) x y) ∂law I ν := by
  let s := keep e w
  let g (i : Fin m ↪ I) (z : Fin m → S) (u : Fin m → S) := h (mix (slots s i) z u)
  have hz : ∀ᵐ x ∂law I ν, ∀ i : Fin m ↪ I, Integrable (g i (x ∘ i)) (law (Fin m) ν) := by
    refine ae_all_iff.mpr fun i => ?_
    have hf : Integrable (fun p : (Fin m → S) × (Fin m → S) => g i p.1 p.2)
        ((law (Fin m) ν).prod (law (Fin m) ν)) :=
      ((Hoeffding.mix_law (slots s i)).integrable_comp hi.1).2 hi
    exact (Hoeffding.tuple_law i).quasiMeasurePreserving.ae hf.prod_right_ae
  filter_upwards [hz] with x hx
  let α (i : Fin m ↪ I) := ∏ l ∈ R.map i, sign (e l)
  have he (i : Fin m ↪ I) :
      Integrable (fun y : I → S => α i * g i (x ∘ i) (y ∘ i)) (law I ν) :=
    (((Hoeffding.tuple_law i).integrable_comp (hx i).1).2 (hx i)).const_mul _
  unfold randomized
  simp_rw [slot_mix]
  rw [integral_finsetSum univ (fun i _ => he i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, pull i (hx i)]
  rfl

def transform (ν : Measure S) (m : ℕ) (a : Fin (m+1))
    (f : (I → Bool) → (I → S) → ℝ) (x : I → S) :=
  avg fun e => ∑ w : I → Bool, mass (grid a) w * ∫ y, f e (mix (keep e w) x y) ∂law I ν

/-- A fixed linear combination of signed conditional means recovers U.
Its coefficients depend only on the order and the number of signed slots. -/
theorem from_signed (R : Finset (Fin m)) {h : (Fin m → S) → ℝ}
    (hs : ∀ x (p : Equiv.Perm (Fin m)), h (x ∘ p) = h x)
    (hi : Integrable h (law (Fin m) ν)) (hz : degenerate ν R.card h) :
    ∀ᵐ x ∂law I ν, U h x = ∑ a, recoveryWeight R.card a * transform ν m a (randomized R h) x := by
  have he := ae_all_iff.mpr fun e : I → Bool =>
    ae_all_iff.mpr fun w => conditional_average R hi e w
  filter_upwards [projection_identity (I := I) R hs hz, he] with x hx he
  rw [← hx]
  refine sum_congr rfl fun a _ => congrArg (_ * ·) (congrArg avg ?_)
  funext e
  rw [resampling_formula]
  exact sum_congr rfl fun w _ => congrArg (_ * ·) (he e w)

variable {A K X : Type*} [Fintype A] [Countable K] [MeasurableSpace X]
variable {p C : ℝ}

def moment (p : ℝ) (μ : Measure X) (F : K → X → ℝ) :=
  ∫⁻ x, ⨆ k, ENNReal.ofReal (|F k x|^p) ∂μ

private lemma weighted (hp : 1 ≤ p) (w : A → ℝ) (hc : ∑ a, |w a| = C) (hC : 0 < C)
    (x : A → ℝ) :
    ENNReal.ofReal (|∑ a, w a * x a|^p) ≤ ENNReal.ofReal (C^p) *
      ∑ a, ENNReal.ofReal (|w a| / C) * ENNReal.ofReal (|x a|^p) := by
  let q := fun a => |w a| / C
  have hq (a) : 0 ≤ q a := div_nonneg (abs_nonneg _) hC.le
  have hsum : ∑ a, q a = 1 := by simp only [q, ← sum_div, hc, div_self hC.ne']
  have hj := (convexOn_rpow hp).map_sum_le (t := univ) (w := q) (p := fun a => |x a|)
    (fun a _ => hq a) hsum (fun a _ => abs_nonneg _)
  simp only [smul_eq_mul] at hj
  have hle : |∑ a, w a * x a| ≤ C * ∑ a, q a * |x a| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [abs_mul, ← mul_assoc]
    unfold q
    field_simp
  have hm := Real.rpow_le_rpow (abs_nonneg _) hle (by linarith : 0 ≤ p)
  rw [Real.mul_rpow hC.le (sum_nonneg fun a _ => mul_nonneg (hq a) (abs_nonneg _))] at hm
  refine (ENNReal.ofReal_le_ofReal (hm.trans
    (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hC.le _)))).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC.le _), ENNReal.ofReal_sum_of_nonneg
    (fun a _ => mul_nonneg (hq a) (Real.rpow_nonneg (abs_nonneg _) _))]
  simp only [ENNReal.ofReal_mul (hq _), q]

private lemma measurable_max (F : K → X → ℝ) (hf : ∀ k, Measurable (F k)) (p : ℝ) :
    Measurable fun x => ⨆ k, ENNReal.ofReal (|F k x|^p) :=
  Measurable.iSup fun k => ((hf k).norm.pow_const _).ennreal_ofReal

private lemma mixture (μ : Measure X) (hp : 1 ≤ p) (w : A → ℝ)
    (hc : ∑ a, |w a| = C) (hC : 0 < C)
    (F : A → K → X → ℝ) (hf : ∀ a k, Measurable (F a k)) :
    moment p μ (fun k x => ∑ a, w a * F a k x) ≤
      ENNReal.ofReal (C^p) * ∑ a, ENNReal.ofReal (|w a| / C) * moment p μ (F a) := by
  let G := fun a x => ⨆ k, ENNReal.ofReal (|F a k x|^p)
  have hg (a) : Measurable (G a) := measurable_max _ (hf a) _
  let q := fun a => ENNReal.ofReal (|w a| / C)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (C^p) * ∑ a, q a * G a x ∂μ := by
      refine lintegral_mono fun x => iSup_le fun k => ?_
      refine (weighted hp w hc hC (fun a => F a k x)).trans ?_
      exact mul_le_mul_right (sum_le_sum (fun a _ => mul_le_mul_right
        (le_iSup (fun j => ENNReal.ofReal (|F a j x|^p)) k) _)) _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum (f := fun a x => q a * G a x) univ (fun a _ => measurable_const.mul (hg a))]
      simp_rw [lintegral_const_mul _ (hg _)]
      rfl

lemma positive_mix (μ : Measure X) (hp : 1 ≤ p) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hc : ∑ a, w a = 1)
    (F : A → K → X → ℝ) (hf : ∀ a k, Measurable (F a k)) :
    moment p μ (fun k x => ∑ a, w a * F a k x) ≤
      ∑ a, ENNReal.ofReal (w a) * moment p μ (F a) := by
  have he : ∑ a, |w a| = 1 := by simpa only [abs_of_nonneg (hw _)] using hc
  simpa only [abs_of_nonneg (hw _), div_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] using
    mixture μ hp w he zero_lt_one F hf

private lemma jensen (μ : Measure X) [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    {f : X → ℝ} (hm : Measurable f) :
    ENNReal.ofReal (|∫ x, f x ∂μ|^p) ≤ ∫⁻ x, ENNReal.ofReal (|f x|^p) ∂μ := by
  have hp0 : 0 < p := by linarith
  by_cases hf : Integrable f μ
  case neg => simp [integral_undef hf, Real.zero_rpow hp0.ne']
  let g := fun x => |f x|^p
  have hn : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
  by_cases ht : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ⊤
  · exact le_top.trans_eq ht.symm
  have hg : Integrable g μ :=
    ⟨(hm.norm.pow_const p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).2 (lt_top_iff_ne_top.2 ht)⟩
  have hcont : Continuous (fun x : ℝ => x ^ p) :=
    continuous_id.rpow_const (fun _ => Or.inr hp0.le)
  have hj := (convexOn_rpow hp).map_integral_le hcont.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => norm_nonneg (f x)) hf.norm hg
  have hle : |∫ x, f x ∂μ|^p ≤ ∫ x, g x ∂μ :=
    (Real.rpow_le_rpow (abs_nonneg _) (norm_integral_le_integral_norm f) hp0.le).trans hj
  rw [integral_eq_lintegral_of_nonneg_ae hn hg.1] at hle
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal ht)

lemma conditional_measurable (s : Finset I) {f : (I → S) → ℝ} (hf : Measurable f) :
    Measurable (Hoeffding.average ν s f) :=
  ((hf.comp (Hoeffding.mix_law (ν := ν) s).measurable).stronglyMeasurable.integral_prod_right').measurable

theorem contraction (s : Finset I) (hp : 1 ≤ p) (F : K → (I → S) → ℝ)
    (hf : ∀ k, Measurable (F k)) :
    moment p (law I ν) (fun k => Hoeffding.average ν s (F k)) ≤ moment p (law I ν) F := by
  let G := fun x => ⨆ k, ENNReal.ofReal (|F k x|^p)
  have hm : Measurable G := measurable_max F hf p
  have ht := Hoeffding.mix_law (ν := ν) s
  change _ ≤ ∫⁻ x, G x ∂law I ν
  rw [← ht.lintegral_comp hm,
    lintegral_prod (fun z : (I → S) × (I → S) => G (mix s z.1 z.2)) (hm.comp ht.measurable).aemeasurable]
  refine lintegral_mono fun x => iSup_le fun k => ?_
  have hk : Measurable (fun y => F k (mix s x y)) :=
    (hf k).comp (ht.measurable.comp measurable_prodMk_left)
  exact (jensen (law I ν) hp hk).trans (lintegral_mono fun y =>
    le_iSup (fun j => ENNReal.ofReal (|F j (mix s x y)|^p)) k)

lemma weighted_le (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1)
    (M : A → ℝ≥0∞) {B : ℝ≥0∞} (hb : ∀ a, M a ≤ B) :
    (∑ a, ENNReal.ofReal (w a) * M a) ≤ B := by
  refine (sum_le_sum (fun a _ => mul_le_mul_right (hb a) (ENNReal.ofReal (w a)))).trans_eq ?_
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs,
    ENNReal.ofReal_one, one_mul]

def randomizedMoment (p : ℝ) (μ : Measure X) (F : (I → Bool) → K → X → ℝ) :=
  ∑ e, ENNReal.ofReal (Fintype.card (I → Bool) : ℝ)⁻¹ * moment p μ (F e)

private lemma step_measurable (a : Fin (m+1)) (e : I → Bool)
    {F : (I → S) → ℝ} (hf : Measurable F) :
    Measurable (fun x => ∑ w, mass (grid a) w * Hoeffding.average ν (keep e w) F x) :=
  Finset.measurable_fun_sum _ fun w _ => measurable_const.mul (conditional_measurable (keep e w) hf)

private lemma transform_measurable (a : Fin (m+1)) {F : (I → Bool) → (I → S) → ℝ}
    (hf : ∀ e, Measurable (F e)) : Measurable (transform ν m a F) :=
  measurable_const.mul (Finset.measurable_fun_sum _ fun e _ => step_measurable a e (hf e))

theorem transform_bound (a : Fin (m+1)) (hp : 1 ≤ p)
    (F : (I → Bool) → K → (I → S) → ℝ) (hf : ∀ e k, Measurable (F e k)) :
    moment p (law I ν) (fun k => transform ν m a (fun e => F e k)) ≤
      randomizedMoment p (law I ν) F := by
  let q := fun _ : I → Bool => (Fintype.card (I → Bool) : ℝ)⁻¹
  let G (e : I → Bool) (k : K) (x : I → S) :=
    ∑ w, mass (grid a) w * Hoeffding.average ν (keep e w) (F e k) x
  have hq : ∑ e, q e = 1 := by simp [q]
  have h1 (k : K) : transform ν m a (fun e => F e k) = fun x => ∑ e, q e * G e k x := by
    funext x
    simp only [transform, avg, mul_sum, q, G, Hoeffding.average]
  simp_rw [h1]
  refine (positive_mix _ hp q (fun _ => by unfold q; positivity) hq G
    (fun e k => step_measurable a e (hf e k))).trans ?_
  unfold randomizedMoment
  refine sum_le_sum fun e _ => mul_le_mul_right ?_ _
  let T (w : I → Bool) (k : K) := Hoeffding.average ν (keep e w) (F e k)
  have hw := mass_nonneg (grid a) (grid_mem a) (I := I)
  refine (positive_mix (law I ν) hp (mass (grid a)) hw (mass_sum _) T
    (fun w k => conditional_measurable _ (hf e k))).trans ?_
  exact weighted_le _ hw (mass_sum _) _ (fun w => contraction (keep e w) hp (F e) (hf e))

lemma bound_with_signs (μ : Measure X) (hp : 1 ≤ p) (w : A → ℝ)
    (F : A → K → X → ℝ) (hf : ∀ a k, Measurable (F a k)) {B : ℝ≥0∞}
    (hb : ∀ a, moment p μ (F a) ≤ B) :
    moment p μ (fun k x => ∑ a, w a * F a k x) ≤
      ENNReal.ofReal ((∑ a, |w a|)^p) * B := by
  let L := ∑ a, |w a|
  have hn : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  rcases hn.eq_or_lt with he|hl
  · have hz (a : A) : w a = 0 := abs_eq_zero.mp
      ((sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).mp he.symm a (mem_univ _))
    simp [hz, moment, Real.zero_rpow (by linarith : p ≠ 0)]
  refine (mixture μ hp w rfl hl F hf).trans ?_
  have hs : ∑ a, |w a| / L = 1 := by rw [← sum_div]; exact div_self hl.ne'
  exact mul_le_mul_right (weighted_le _ (fun a => div_nonneg (abs_nonneg _) hl.le) hs _ hb) _

private lemma sign_measurable (R : Finset (Fin m)) {h : (Fin m → S) → ℝ}
    (hh : Measurable h) (e : I → Bool) : Measurable (randomized R h e) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
    (hh.comp (Measurable.of_eval fun j => measurable_pi_apply (i j)))

def recoveryCost (m r : ℕ) := ∑ a : Fin (m+1), |recoveryWeight r a|

/-- For any countable class of symmetric, integrable kernels with no
projections below r, signs on r positions suffice to control every
moment p ≥ 1 of the original process. -/
theorem lower (R : Finset (Fin m)) (hp : 1 ≤ p) (H : K → (Fin m → S) → ℝ)
    (hm : ∀ k, Measurable (H k)) (hi : ∀ k, Integrable (H k) (law (Fin m) ν))
    (hs : ∀ k x (p : Equiv.Perm (Fin m)), H k (x ∘ p) = H k x)
    (hz : ∀ k, degenerate ν R.card (H k)) :
    moment p (law I ν) (fun k => U (H k)) ≤
      ENNReal.ofReal ((recoveryCost m R.card)^p) *
        randomizedMoment (I := I) p (law I ν) (fun e k => randomized R (H k) e) := by
  let T (a : Fin (m+1)) (k : K) := transform ν m a (randomized (I := I) R (H k))
  have he : moment p (law I ν) (fun k => U (H k)) =
      moment p (law I ν) (fun k x => ∑ a, recoveryWeight R.card a * T a k x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun k => from_signed (I := I) R (hs k) (hi k) (hz k))]
      with x hx
    exact iSup_congr fun k => by simp only [hx k, T]
  rw [he]
  exact bound_with_signs _ hp _ T
    (fun a k => transform_measurable a (sign_measurable R (hm k)))
    (fun a => transform_bound a hp _ (fun e k => sign_measurable R (hm k) e))

end SomeBounds.Decoupling.Partial
