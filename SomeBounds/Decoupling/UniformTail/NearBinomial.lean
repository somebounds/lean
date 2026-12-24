import SomeBounds.Decoupling.UniformTail.UResult

section

/-!
# Independent thinning of a vector of indicators
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def bit (x : Bool) : ℝ := if x then 1 else 0
def coin (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p
def total (x : Fin r → Bool) := ∑ i, bit (x i)
def mass (p : ℝ) (x : Fin r → Bool) := ∏ i, coin p (x i)
def thin (α : ℝ) (x y : Fin r → Bool) :=
  ∏ i, coin (α*bit (x i)) (y i)

lemma bit_nn (x : Bool) : 0 ≤ bit x := by cases x <;> simp [bit]

lemma coin_nn (hp : 0 ≤ p) (hp' : p ≤ 1) (x : Bool) : 0 ≤ coin p x := by
  cases x <;> simp [coin,hp,hp']

lemma bit_prob (ha : 0 ≤ α) (ha' : α ≤ 1) (x : Bool) :
    0 ≤ α*bit x ∧ α*bit x ≤ 1 := by cases x <;> simp [bit,ha,ha']

lemma thin_nn (ha : 0 ≤ α) (ha' : α ≤ 1) (x y : Fin r → Bool) :
    0 ≤ thin α x y := by
  apply prod_nonneg
  intro i _
  exact coin_nn (bit_prob ha ha' _).1 (bit_prob ha ha' _).2 _

lemma thin_zero (ha : 0 ≤ α) (ha' : α ≤ 1) (x : Fin r → Bool) :
    (1-α)^r ≤ thin α x (fun _ => false) := by
  rw [show (1-α)^r = ∏ _i : Fin r, (1-α) by simp]
  refine Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr ha') fun i _ => ?_
  cases x i <;> simp [coin,bit,ha]

lemma coin_total (p : ℝ) : ∑ x, coin p x = 1 := by
  rw [Fintype.sum_bool]
  simp [coin]

lemma coin_thin (p α : ℝ) (y : Bool) :
    ∑ x, coin p x * coin (α*bit x) y = coin (p*α) y := by
  rw [Fintype.sum_bool]
  cases y <;> simp [coin,bit]
  ring

lemma thin_total (α : ℝ) (x : Fin r → Bool) : ∑ y, thin α x y = 1 := by
  unfold thin
  rw [← Fintype.prod_sum (fun i y => coin (α*bit (x i)) y)]
  simp only [coin_total,prod_const_one]

lemma thin_law (p α : ℝ) (y : Fin r → Bool) :
    ∑ x, mass p x * thin α x y = mass (p*α) y := by
  simp only [mass,thin,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => coin p x * coin (α*bit x) (y i))]
  simp only [coin_thin]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Expected number retained after a fixed set of successes
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

lemma thin_one (α : ℝ) (x : Fin r → Bool) (i : Fin r) :
    ∑ y, thin α x y * bit (y i) = α * bit (x i) := by
  let g (k : Fin r) (b : Bool) := if k = i then bit b else 1
  have he (y : Fin r → Bool) : bit (y i) = ∏ k, g k (y k) := by
    simp [g]
  conv_lhs => simp only [thin,he,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k b => coin (α*bit (x k)) b * g k b)]
  have h (k : Fin r) : ∑ b, coin (α*bit (x k)) b * g k b =
      if k = i then α*bit (x i) else 1 := by
    by_cases hki : k = i
    · subst k
      simp [g,coin,bit]
    simp only [g,hki,ite_false,mul_one,coin_total]
  simp only [h]
  simp

lemma thin_mean (α : ℝ) (x : Fin r → Bool) :
    ∑ y, thin α x y * total y = α * total x := by
  simp only [total,mul_sum]
  rw [sum_comm]
  simp only [thin_one]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# The most a common event can collect from the count
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def excess (r : ℕ) (p j : ℝ) :=
  ∑ y : Fin r → Bool, mass p y * max (total y - j) 0

def kept (a : (Fin r → Bool) → ℝ) (α : ℝ) (y : Fin r → Bool) :=
  ∑ x, a x * thin α x y

variable {a : (Fin r → Bool) → ℝ}

lemma kept_mean (a : (Fin r → Bool) → ℝ) (α : ℝ) :
    ∑ y, kept a α y * total y = α * ∑ x, a x * total x := by
  simp only [kept,sum_mul]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl ?_) (mul_sum _ _ _).symm
  intro x _
  simp only [mul_assoc,← mul_sum,thin_mean]
  ring

lemma kept_zero (ha : ∀ x, 0 ≤ a x) (hl : 0 ≤ α) (hu : α ≤ 1) :
    (1-α)^r * ∑ x, a x ≤ kept a α (fun _ => false) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (thin_zero hl hu i) (ha i)

lemma kept_bound (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, a x ≤ mass p x)
    (hl : 0 ≤ α) (hu : α ≤ 1) (y : Fin r → Bool) :
    0 ≤ kept a α y ∧ kept a α y ≤ mass (p*α) y := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (ha i) (thin_nn hl hu _ _)),?_⟩
  rw [← thin_law]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (thin_nn hl hu _ _)

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Strict slack when every success can be deleted
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def none (r : ℕ) : Fin r → Bool := fun _ => false

def useMass (b : (Fin r → Bool) → ℝ) (y : Fin r → Bool) :=
  if y = none r then 0 else b y

lemma use_le {a : (Fin r → Bool) → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hl : 0 ≤ α) (hu : α < 1) (hq : 0 < q) (hm : (∑ x, a x) ≤ q) :
    ∑ y, useMass (kept a α) y < q := by
  have he : ∑ y, kept a α y = ∑ x, a x := by
    unfold kept
    rw [sum_comm]
    simp only [← mul_sum,thin_total,mul_one]
  let d := (1-α)^r
  have hd : 0 < d := pow_pos (sub_pos.mpr hu) _
  have hd' : d ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hu.le) (by linarith)
  have h : (∑ y, useMass (kept a α) y) + kept a α (none r) = ∑ x, a x := by
    rw [← he]
    have eq : kept a α (none r) = ∑ y, if y = none r then kept a α y else 0 := by simp
    conv_lhs => rhs; rw [eq]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = none r <;> simp [useMass,hi]
  have ht : d * ∑ x, a x ≤ kept a α (none r) := kept_zero ha hl hu.le
  linarith only [h,ht,mul_pos hd hq,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hd')]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# An upper bound at any positive cutoff for the binomial count
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

lemma charge_le {b : (Fin r → Bool) → ℝ}
    (hb : ∀ y, 0 ≤ b y ∧ b y ≤ mass u y) (j : ℝ) :
    ∑ y, b y * total y ≤ j * (∑ y, useMass b y) + excess r u j := by
  unfold excess
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y = none r
  · have hz : total y = 0 := by simp [hy,total,none,bit]
    rw [show useMass b y = 0 by simp [useMass,hy],mul_zero,zero_add]
    conv_lhs => rw [hz,mul_zero]
    exact mul_nonneg ((hb y).1.trans (hb y).2) (le_max_right _ _)
  rw [useMass,ite_eq_right hy]
  have he := mul_le_mul_of_nonneg_left (le_max_left (total y - j) 0) (hb y).1
  have hu := mul_le_mul_of_nonneg_right (hb y).2 (le_max_right (total y - j) 0)
  linarith only [he,hu]

theorem thin_cut {a : (Fin r → Bool) → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ x, a x ≤ mass p x) (hm : (∑ x, a x) ≤ q) (hq : 0 < q)
    (hl : 0 ≤ α) (hu : α < 1) (hj : 0 < j) :
    α * ∑ x, a x * total x < j*q + excess r (p*α) j := by
  rw [← kept_mean]
  exact (charge_le (kept_bound ha hb hl hu.le) j).trans_lt
    (add_lt_add_left (mul_lt_mul_of_pos_left (use_le ha hl hu hq hm) hj) _)

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Split a common event according to which rectangles are large
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] (B : Fin r → Set Ω)

def oneBit (b : Bool) (G : Set Ω) := if b then G else Gᶜ
def code (z : Ω) (i : Fin r) := decide (z ∈ B i)
def piece (x : Fin r → Bool) := {z | code B z = x}

omit [MeasurableSpace Ω] in
lemma code_bit (z : Ω) (x : Fin r → Bool) :
    z ∈ piece B x ↔ ∀ i, z ∈ oneBit (x i) (B i) := by
  rw [piece,Set.mem_ofPred_eq,funext_iff]
  exact forall_congr' fun i => by cases x i <;> simp [oneBit,code]

omit [MeasurableSpace Ω] in
lemma piece_unique {z : Ω} {x y : Fin r → Bool} (hx : z ∈ piece B x)
    (hy : z ∈ piece B y) : x = y := (show code B z = x from hx).symm.trans hy

lemma piece_meas (hB : ∀ i, MeasurableSet (B i)) (x : Fin r → Bool) :
    MeasurableSet (piece B x) := by
  have he : piece B x = ⋂ i, oneBit (x i) (B i) := by
    ext
    rw [code_bit,Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  cases hi : x i
  · exact (hB _).compl
  · exact hB _

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma split_prob (hB : ∀ i, MeasurableSet (B i)) (A : Set Ω) (hm : MeasurableSet A) :
    μ.real A = ∑ x, μ.real (piece B x ∩ A) := by
  have he : A = ⋃ x, piece B x ∩ A := by
    ext z
    constructor
    · exact fun hz => Set.mem_iUnion.mpr ⟨code B z,rfl,hz⟩
    intro hz
    obtain ⟨_,_,h⟩ := Set.mem_iUnion.mp hz
    exact h
  conv_lhs => rw [he]
  apply measureReal_iUnion_fintype _ (fun x => (piece_meas B hB x).inter hm)
  intro x y h
  exact Set.disjoint_left.mpr fun _ hx hy => h (piece_unique B hx.1 hy.1)

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Sum the joint probabilities over the rows
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {B : Fin r → Set Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}

lemma one_row (hB : ∀ i, MeasurableSet (B i)) (hm : MeasurableSet A) (i : Fin r) :
    μ.real (B i ∩ A) = ∑ x, μ.real (piece B x ∩ A) * bit (x i) := by
  rw [split_prob B μ hB _ ((hB _).inter hm)]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x i
  · have he : piece B x ∩ (B i ∩ A) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨hz,hi,_⟩
      have h := (code_bit B z x).mp hz i
      rw [hx] at h
      exact h hi
    rw [he]
    simp [bit]
  have he : piece B x ∩ (B i ∩ A) = piece B x ∩ A := by
    ext z
    constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    rintro ⟨hz,ha⟩
    have h := (code_bit B z x).mp hz i
    rw [hx] at h
    exact ⟨hz,h,ha⟩
  simp [he,bit]

theorem count_rows (hB : ∀ i, MeasurableSet (B i)) (hm : MeasurableSet A)
    (hw : ∀ i, w ≤ μ.real (B i ∩ A)) :
    r*w ≤ ∑ x, μ.real (piece B x ∩ A) * total x := by
  simp only [total,mul_sum]
  rw [sum_comm]
  have h (i : Fin r) := (hw i).trans_eq (one_row hB hm i)
  exact le_trans (by simp) (sum_le_sum (s := univ) (fun i _ => h i))

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# The full distribution of the success pattern in the common pool
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

variable {W S : Type*} [Fintype W] [MeasurableSpace S] (ν : Measure S)
    [IsProbabilityMeasure ν] (c r : ℕ) (G : Set (W → S))

def matchesRow (i : Fin r) := {z : Pool W c r → S | z ∘ row c i ∈ G}

omit [Fintype W] in
lemma matches_meas (hg : MeasurableSet G) (i : Fin r) :
    MeasurableSet (matchesRow c r G i) :=
  hg.preimage (Measurable.of_eval fun w => measurable_pi_apply (row c i w))

lemma pattern_prob (hg : MeasurableSet G) (x : Fin r → Bool) :
    (law (Pool W c r) ν).real (piece (matchesRow c r G) x) = mass ((law W ν).real G) x := by
  let u : Fin r × W ↪ Pool W c r := ⟨Sum.inr,Sum.inr_injective⟩
  let event : Set (Fin r × W → S) :=
    ⋂ i, {z | (fun w => z (i,w)) ∈ oneBit (x i) G}
  have hbit (i) : MeasurableSet (oneBit (x i) G) := by
    cases x i
    · exact hg.compl
    · exact hg
  have hm : MeasurableSet event := MeasurableSet.iInter fun i =>
    (hbit i).preimage (Measurable.of_eval fun w => measurable_pi_apply (i,w))
  have he : piece (matchesRow c r G) x = (fun z => z ∘ u) ⁻¹' event := by
    ext z
    rw [code_bit]
    simp only [event,Set.mem_preimage,Set.mem_iInter,Set.mem_ofPred_eq]
    exact forall_congr' fun i => by cases x i <;> rfl
  have hf : flatten r ⁻¹' event = Set.univ.pi (fun i => oneBit (x i) G) := by
    ext z
    simp [event,flatten,Set.mem_pi]
  rw [he,Measure.real,(select_law ν u).measure_preimage hm.nullMeasurableSet,
    ← (flat_law ν r).measure_preimage hm.nullMeasurableSet,hf,law,Measure.pi_pi,
    ENNReal.toReal_prod,mass]
  refine prod_congr rfl fun i _ => ?_
  change (law W ν).real (oneBit (x i) G) = _
  cases x i
  · exact (measureReal_compl hg).trans (by rw [probReal_univ]; rfl)
  · rfl

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Evaluate the count at a proposed upper bound for the rectangle probability
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def cost (r : ℕ) (u q j : ℝ) := (j*q+excess r u j) / (r:ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {B : Fin r → Set Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}

theorem evaluate (hr : 0 < r) (hj : 0 < j) (hu : 0 < u) (hp : u < p)
    (hB : ∀ i, MeasurableSet (B i)) (hlaw : ∀ x, μ.real (piece B x) = mass p x)
    (hm : MeasurableSet A) (hq : 0 < q) (hA : μ.real A ≤ q)
    (hw : ∀ i, w ≤ μ.real (B i ∩ A)) :
    u/p * w < cost r u q j := by
  let a (x) := μ.real (piece B x ∩ A)
  have ha (x) : 0 ≤ a x := measureReal_nonneg
  have hb (x) : a x ≤ mass p x :=
    (measureReal_mono (Set.inter_subset_left)).trans_eq (hlaw x)
  have ht : (∑ x, a x) ≤ q := (split_prob B μ hB _ hm).ge.trans hA
  have hp' := hu.trans hp
  have hn : 0 ≤ u/p := div_nonneg hu.le hp'.le
  have hc := thin_cut ha hb ht hq hn ((div_lt_one hp').mpr hp) hj
  rw [mul_div_cancel₀ _ hp'.ne'] at hc
  rw [cost,lt_div_iff₀ (by positivity : 0 < (r:ℝ))]
  rw [mul_assoc,mul_comm w]
  exact (mul_le_mul_of_nonneg_left (count_rows hB hm hw) hn).trans_lt hc

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Bound one intersection with any allowable number of independent copies
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E) (t : ℝ)


theorem joint_cost {j u q : ℝ} (a : Fin m → Bool) (hr : 0 < r)
    (hfit : r * (used D a).card ≤ b + (used D a).card) (hj : 0 < j) (hu : 0 < u)
    (hp : u < rect ν h t D) (hq : 0 < q) (ht : prob ν h t (size D b a) ≤ q) :
    u / rect ν h t D * joint ν h t D b a < cost r u q j := by
  let c := b + (used D a).card - r * (used D a).card
  have hc : c + r * (used D a).card = b + (used D a).card := Nat.sub_add_cancel hfit
  let μ := law (Pool (Σ j, D j) c r) ν
  let Y := positions (used D a) c r
  let A := toMeasurable μ (onSet h t Y)
  let G := toMeasurable (law (Σ j, D j) ν) (box h t D)
  let B (i : Fin r) := {x : Pool (Σ j, D j) c r → S | x ∘ row c i ∈ G}
  have hg : MeasurableSet G := measurableSet_toMeasurable _ _
  have hp' : (law (Σ j, D j) ν).real G = rect ν h t D := by
    rw [rect,Measure.real,Measure.real,measure_toMeasurable]
  have hu' : μ.real A ≤ prob ν h t (size D b a) := by
    have he : Y.card = size D b a := by rw [size_eq]; exact (positions_card _ _ _).trans hc
    rw [← he]
    refine le_trans ?_ (onSet_le ν h t Y)
    unfold Measure.real A
    rw [measure_toMeasurable]
  have hw (i : Fin r) : joint ν h t D b a ≤ μ.real (B i ∩ A) :=
    in_pool ν h t a c i hc (subset_toMeasurable _ _) (subset_toMeasurable _ _)
  have hlaw (x : Fin r → Bool) : μ.real (piece B x) = mass (rect ν h t D) x := by
    rw [← hp']
    exact pattern_prob ν c r G hg x
  exact evaluate hr hj hu hp (matches_meas c r G hg) hlaw
    (measurableSet_toMeasurable _ _) hq (hu'.trans ht) hw

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# A comparison using only the upper tails and the proposed target
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {m b r : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
    {S H E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]
    (ν : Measure S) [IsProbabilityMeasure ν] (h : H → (Fin m → S) → E) (t : ℝ)


variable [NormedSpace ℝ E] {β t u q : ℝ} {n₀ : ℕ}

theorem at_target (hm : 0 < m) (ht : 0 < t) (hu : 0 < u)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β ≤ 1) (hc : Balls ν h b t β)
    (n : (Fin m → Bool) → ℕ) (hn : Copies D b n)
    (j T : (Fin m → Bool) → ℝ) (hj : ∀ a ∈ rest m, 0 < j a)
    (hT : ∀ a ∈ rest m, 0 < T a)
    (htail : ∀ a ∈ rest m, prob ν h t (size D b a) ≤ T a)
    (he : (∑ a ∈ rest m, cost (n a) u (T a) (j a)) ≤ (1-β)*u) :
    rect ν h t D ≤ u := by
  by_contra! hp
  have hne : (rest m).Nonempty := by
    have hz := rest_pos hm
    rw [← rest_card] at hz
    exact card_pos.mp (by exact_mod_cast hz)
  have hc' := joint_sum (D := D) ν h hm ht hs hβ hc
  have hl := mul_le_mul_of_nonneg_left hc' (div_nonneg hu.le (hu.trans hp).le)
  rw [mul_left_comm,div_mul_cancel₀ _ (hu.trans hp).ne',mul_sum] at hl
  apply (lt_irrefl ((1-β)*u))
  refine lt_of_le_of_lt hl (lt_of_lt_of_le ?_ he)
  exact sum_lt_sum_of_nonempty hne fun a ha =>
    joint_cost ν h t a (hn a ha).1 (hn a ha).2 (hj a ha) hu hp (hT a ha) (htail a ha)

theorem strict_cutoff (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Balls ν h b t β)
    (n : (Fin m → Bool) → ℕ) (hn : Copies D b n)
    (j : (Fin m → Bool) → ℝ) (hj : ∀ a ∈ rest m, 0 < j a)
    (he : (∑ a ∈ rest m, cost (n a) (2^m*q) q (j a)) ≤ (1-β)*(2^m*q))
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  rcases hq.eq_or_lt with hz | hq'
  · have hh := (directional ν h hm ht hs hβ.le hc).trans (bound_sum ν h ht hb hq htail)
    rw [← hz,mul_zero] at hh ⊢
    exact nonpos_of_mul_nonpos_right hh (sub_pos.mpr hβ)
  exact at_target ν h hm ht (by positivity) hs hβ.le hc n hn j (fun _ => q) hj
    (fun _ _ => hq') (choice_le ν h ht hb hq htail) he

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Binomial recursion and its first two moments
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def meanN (r : ℕ) (u : ℝ) (f : ℝ → ℝ) :=
  ∑ x : Fin r → Bool, mass u x * f (total x)

lemma mean_zero (u : ℝ) (f : ℝ → ℝ) : meanN 0 u f = f 0 := by
  simp [meanN,mass,total]

lemma mean_next (r : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    meanN (r+1) u f = u * meanN r u (fun n => f (1+n)) + (1-u)*meanN r u f := by
  let e : Bool × (Fin r → Bool) ≃ (Fin (r+1) → Bool) :=
    Fin.consEquiv (fun _ => Bool)
  have h (b) (x) : mass u (e (b,x)) = coin u b * mass u x ∧
      total (e (b,x)) = bit b + total x := by
    simp [mass,total,Fin.prod_univ_succ,Fin.sum_univ_succ,e,Fin.consEquiv]
  unfold meanN
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [(h _ _).1,(h _ _).2,mul_sum,mul_assoc]
  simp [bit,coin]

lemma mean_linear (r : ℕ) (u a b : ℝ) :
    meanN r u (fun n => a + b*n) = a + b*(r*u) := by
  induction r generalizing a with
  | zero => simp [mean_zero]
  | succ r ih =>
    rw [mean_next,show (fun n : ℝ => a+b*(1+n)) = fun n => (a+b)+b*n from
      funext fun n => by ring,ih,ih]
    push_cast
    ring

lemma mean_quadratic (r : ℕ) (u a b c : ℝ) :
    meanN r u (fun n => a + b*n + c*n^2) =
      a + b*(r*u) + c*((r*u)^2 + r*u*(1-u)) := by
  induction r generalizing a b with
  | zero => simp [mean_zero]
  | succ r ih =>
    rw [mean_next,show (fun n : ℝ => a+b*(1+n)+c*(1+n)^2) =
      fun n => (a+b+c)+(b+2*c)*n+c*n^2 from funext fun n => by ring,ih,ih]
    push_cast
    ring

lemma excess_next (r : ℕ) (u j : ℝ) :
    excess (r+1) u j = u * excess r u (j-1) + (1-u)*excess r u j := by
  change meanN (r+1) u (fun n => max (n-j) 0) = _
  rw [mean_next,show (fun n : ℝ => max (1+n-j) 0) = (fun n => max (n-(j-1)) 0)
    by ext; congr 1; ring]
  rfl

lemma excess_zero (u j : ℝ) : excess 0 u j = max (0-j) 0 :=
  mean_zero u (fun n => max (n-j) 0)

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# The same number of copies for every selected set of blocks
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
  {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
  (h : H → (Fin m → S) → ℝ) {t β q j : ℝ}

theorem common (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Sides ν h b t β) (hr : 1 ≤ r)
    (hfit : (r - 1) * (∑ i, Fintype.card (D i)) ≤ b) (hj : 0 < j)
    (he : (2^m-1)*cost r (2^m*q) q j ≤ (1-β)*(2^m*q))
    (hq : 0 ≤ q)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  refine strict_cutoff ν h hm ht hb hs hβ (sides_balls ν h hc) _
    (fits_all D hr hfit) (fun _ => j) (fun _ _ => hj) ?_ hq htail
  rw [sum_const,nsmul_eq_mul,rest_card]
  exact he

lemma excess_two (u : ℝ) : excess 2 u 1 = u^2 := by
  norm_num [excess_next,excess_zero,max_def]
  ring

lemma excess_four (u : ℝ) : excess 4 u 2 = 4*u^3-2*u^4 := by
  norm_num [excess_next,excess_zero,max_def]
  ring

theorem pair (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hc : Sides ν h b t (1/2))
    (hfit : (∑ i, Fintype.card (D i)) ≤ b)
    (hq : 0 ≤ q) (he : (2^m-1)*(2^m)^2*q ≤ 1)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  refine common ν h hm ht hb hs (by norm_num) hc (by decide : 1 ≤ 2) (by simpa using hfit)
    zero_lt_one ?_ hq htail
  rw [cost,excess_two]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he hq]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Bound the excess with a quadratic tangent to both linear pieces
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

def cutoff (r : ℕ) (u q v : ℝ) := r*u+(1-2*q)*v

lemma tangent (v : ℝ) (a x q : ℝ) :
    4*v * max (x-(a+(1-2*q)*v)) 0 ≤ (x-a+2*q*v)^2 := by
  rcases le_total (x-(a+(1-2*q)*v)) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact sq_nonneg _
  rw [max_eq_left h]
  linarith only [sq_nonneg (x-a-2*(1-q)*v)]

lemma excess_variance (r : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (q v : ℝ) :
    4*v * excess r u (cutoff r u q v) ≤ r*u*(1-u) + 4*q^2*v^2 := by
  let d := 2*q*v-r*u
  have h : 4*v * excess r u (cutoff r u q v) ≤
      meanN r u (fun n => d^2 + 2*d*n + 1*n^2) := by
    rw [excess,meanN,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    have hm : 0 ≤ mass u x := prod_nonneg fun _ _ => coin_nn hu hu' _
    refine mul_le_mul_of_nonneg_left ((tangent v ((r:ℝ)*u) (total x) q).trans_eq ?_) hm
    unfold d
    ring
  refine h.trans_eq ?_
  rw [mean_quadratic]
  unfold d
  ring

theorem cost_variance (hr : 0 < r) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (q v : ℝ) :
    4*v*r*cost r u q (cutoff r u q v) ≤
      4*v*r*u*q + r*u*(1-u) + 4*q*(1-q)*v^2 := by
  rw [cost,mul_assoc (4*v),mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
  have h := excess_variance r hu hu' q v
  generalize excess r u (cutoff r u q v) = e at *
  unfold cutoff
  linarith only [h]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# Choose a cutoff using only the variance and the available margin
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {r : ℕ} {p u α q w j : ℝ}

lemma choose_cost {K d : ℝ} (hr : 0 < r) (hk : 2 ≤ K)
    (hq : 0 ≤ q) (hs : K*q < 1) (hd : 0 < d)
    (h : (1-K*q)*(1-q) ≤ r*K*d^2) :
    ∃ j, 0 < j ∧ cost r (K*q) q j ≤ (K*q)*(q+d) := by
  have hk' : 0 < K := by linarith
  have hnn : 0 ≤ K*q := by positivity
  have h2 : 0 < 1-2*q := by linarith only [hs,mul_le_mul_of_nonneg_right hk hq]
  have h1 : 0 < 1-q := by linarith only [h2]
  let v := r*K*d / (2*(1-q))
  have hv : 0 < v := by unfold v; positivity
  have hx : 2*(1-q)*v = r*K*d := by
    unfold v
    exact mul_div_cancel₀ _ (by positivity)
  have hh : 1-K*q ≤ 2*v*d := by
    apply le_of_mul_le_mul_right _ h1
    exact h.trans_eq (by linarith only [congrArg (· * d) hx])
  refine ⟨cutoff r (K*q) q v,by unfold cutoff; positivity,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 4*v*(r:ℝ) by positivity)
  refine (cost_variance hr hnn hs.le q v).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ (r:ℝ)*(K*q) by positivity),
    congrArg (· * (2*q*v)) hx]

end SomeBounds.Decoupling.BinomialTest
end
end

section

/-!
# A sample-size criterion for the original probability and threshold factors
-/

open Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
noncomputable section
namespace SomeBounds.Decoupling.BinomialTest
open Rectangular StrictWindow Packing

variable {m b r n₀ : ℕ} {D : Fin m → Type*} [∀ j, Fintype (D j)]
  {S H : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
  (h : H → (Fin m → S) → ℝ) {t β q j : ℝ}

theorem by_variance (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Sides ν h b t β) (hr : 1 ≤ r)
    (hfit : (r - 1) * (∑ i, Fintype.card (D i)) ≤ b)
    (hq : 0 ≤ q) {d : ℝ} (hd : 0 < d)
    (hbudget : β+(2^m-1)*(q+d) ≤ 1)
    (he : (1-2^m*q)*(1-q) ≤ r*2^m*d^2)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  by_cases hl : 2^m*q < 1
  · have hk : 2 ≤ (2:ℝ)^m :=
      le_trans (by norm_num : (2:ℝ) ≤ 2^1) (pow_le_pow_right₀ (by norm_num) hm)
    obtain ⟨a,ha,ha'⟩ := choose_cost hr hk hq hl hd he
    refine common ν h hm ht hb hs hβ hc hr hfit ha ?_ hq htail
    have hh := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr (one_le_two.trans hk))
    have hz := mul_le_mul_of_nonneg_right hbudget (show 0 ≤ 2^m*q by positivity)
    linarith only [hh,hz]
  exact (show rect ν h t D ≤ 1 from measureReal_le_one).trans (le_of_not_gt hl)

theorem size_bound (hm : 0 < m) (ht : 0 < t) (hb : Admissible D n₀ b)
    (hs : ∀ l x (p : Equiv.Perm (Fin m)), h l (x ∘ p) = h l x)
    (hβ : β < 1) (hc : Sides ν h b t β) (hr : 1 ≤ r)
    (hfit : (r - 1) * (∑ i, Fintype.card (D i)) ≤ b)
    (hq : 0 ≤ q)
    (hmargin : 0 < 1-β-(2^m-1)*q)
    (he : (2^m-1)^2 * ((1-2^m*q)*(1-q)) ≤ r*2^m*(1-β-(2^m-1)*q)^2)
    (htail : ∀ k, n₀ < k → k ≤ n₀ + ∑ i, Fintype.card (D i) → prob ν h t k ≤ q) :
    rect ν h t D ≤ 2^m*q := by
  have hp : 0 < (2:ℝ)^m-1 := rest_pos hm
  refine by_variance ν h hm ht hb hs hβ hc hr hfit hq (div_pos hmargin hp) ?_ ?_ htail
  · rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ ((2^m-1)^2)]
  exact he

end SomeBounds.Decoupling.BinomialTest
end
end

