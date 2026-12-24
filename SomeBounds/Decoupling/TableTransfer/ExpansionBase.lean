import Mathlib
import SomeBounds.Decoupling.BanachExpansion

-- SlotSum.lean

/-!
# Sum one coordinate at a time

Weights can be probabilities or counting weights. A slot outside
the list is fixed at its initial value. Once all slots are included,
the initial values no longer enter the sum.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {D A E : Type*} [Fintype D] [Fintype A] [AddCommGroup E] [Module ℝ E]
  {d : D} {ds : List D}

def cost (w : D → A → ℝ) (ds : List D) (u x : D → A) (j : D) :=
  if j ∈ ds then w j (x j) else if x j = u j then 1 else 0

def weight (w : D → A → ℝ) (ds : List D) (u x : D → A) :=
  ∏ j, cost w ds u x j

def total (w : D → A → ℝ) (ds : List D) (u : D → A) (f : (D → A) → E) :=
  ∑ x, weight w ds u x • f x

omit [Fintype A] in
lemma weight_miss (w : D → A → ℝ) (u x : D → A) (hd : d ∉ ds) (hx : x d ≠ u d) :
    weight w ds u x = 0 := by
  exact prod_eq_zero (mem_univ d) (by simp [cost,hd,hx])

lemma total_nil (w : D → A → ℝ) (u : D → A) (f : (D → A) → E) :
    total w [] u f = f u := by
  unfold total
  rw [sum_eq_single u]
  · simp [weight,cost]
  · intro x _ hx
    obtain ⟨d,hd⟩ := Function.ne_iff.mp hx
    rw [weight_miss w u x (List.not_mem_nil (a := d)) hd,zero_smul]
  · simp

omit [Fintype A] in
lemma weight_cons (w : D → A → ℝ) (u x : D → A) (hd : d ∉ ds) :
    w d (x d) * weight w ds (Function.update u d (x d)) x = weight w (d :: ds) u x := by
  unfold weight
  rw [← mul_prod_erase _ (cost w ds _ x) (mem_univ d),
    ← mul_prod_erase _ (cost w (d :: ds) u x) (mem_univ d)]
  have he : cost w ds (Function.update u d (x d)) x d = 1 := by simp [cost,hd]
  rw [he,one_mul,show cost w (d :: ds) u x d = w d (x d) by simp [cost]]
  congr 1
  exact prod_congr rfl fun j hj => by simp [cost,(mem_erase.mp hj).1]

lemma total_cons (w : D → A → ℝ) (u : D → A) (f : (D → A) → E) (hd : d ∉ ds) :
    total w (d :: ds) u f = ∑ a, w d a •
      total w ds (Function.update u d a) (fun x => f (Function.update x d a)) := by
  unfold total
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x d)]
  · rw [Function.update_eq_self,smul_smul,weight_cons w u x hd]
  · intro a _ ha
    have h : x d ≠ Function.update u d a d := by simpa using ha.symm
    rw [weight_miss w _ _ hd h,zero_smul,smul_zero]
  · simp

theorem total_full (w : D → A → ℝ) (u : D → A) (f : (D → A) → E)
    (hs : ∀ j, j ∈ ds) :
    total w ds u f = ∑ x, (∏ j, w j (x j)) • f x := by
  simp only [total,weight,cost,hs,↓reduceIte]

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotMeans.lean

/-!
# Move a fixed test through all averages over other rows

A fixed linear insertion commutes with every other row sum. A test is
a linear combination of insertions. Taking a supremum after fixing
the other rows can only increase the result.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
  {r s : Row L S V} {ms : List (Row L S V)} {N K : Seminorm ℝ V}

lemma put_sum (h : Compatible r s) (i : L) (a : S) (x : L → S) (v : V) :
    r.put i a (s.sumMap x v) = s.sumMap x (r.put i a v) := by
  simp only [Row.sumMap,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun j _ => h i a j (x j) v

lemma test_sum (h : Compatible r s) (f : L → S → ℝ) (x : L → S) (v : V) :
    r.test f (s.sumMap x v) = s.sumMap x (r.test f v) := by
  simp only [Row.test,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,put_sum h]

def means : List (Row L S V) → Seminorm ℝ V → Seminorm ℝ V
  | [], M => M
  | t :: ts, M => t.mean (means ts M)

lemma mean_mono (s : Row L S V) (h : ∀ y, N y ≤ K y) (v : V) :
    s.mean N v ≤ s.mean K v :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h (s.sumMap x v)) (s.law_nn x)

lemma through (T : V →ₗ[ℝ] V) (M : Seminorm ℝ V)
    (hc : ∀ t ∈ ms, ∀ x y, T (t.sumMap x y) = t.sumMap x (T y)) (v : V) :
    means ms M (T v) = means ms (M.comp T) v := by
  induction ms generalizing v with
  | nil => rfl
  | cons t ts ih =>
    have ht := hc t List.mem_cons_self
    have hs := ih (fun a ha => hc a (List.mem_cons_of_mem t ha))
    change (∑ x, t.law x * means ts M (t.sumMap x (T v))) =
      ∑ x, t.law x * means ts (M.comp T) (t.sumMap x v)
    exact sum_congr rfl fun x _ => by rw [← ht,hs]

lemma weak_test (r : Row L S V) (M : Seminorm ℝ V) (f : r.unit) (y : V) :
    M (r.test f.val y) ≤ r.weak M y := by
  have he : M.comp (r.test f.val) ≤ r.weak M := le_ciSup (r.weak_bdd M) f
  exact he y

lemma means_mono (ms : List (Row L S V)) (h : ∀ y, N y ≤ K y) (v : V) :
    means ms N v ≤ means ms K v := by
  induction ms generalizing v with
  | nil => exact h v
  | cons s ss ih => exact mean_mono s ih v

lemma through_test (hc : ∀ t ∈ ms, Compatible r t) (h : ∀ y, K y ≤ means ms N y)
    (v : V) : r.weak K v ≤ means ms (r.weak N) v := by
  have hn : Nonempty r.unit := ⟨⟨fun _ _ => 0,by simp [Row.unit]⟩⟩
  rw [Row.weak_apply]
  refine ciSup_le fun f => (h _).trans ?_
  rw [through _ _ (fun t ht => test_sum (hc t ht) f.val)]
  exact means_mono ms (weak_test r N f) v

lemma through_put (hc : ∀ t ∈ ms, Compatible r t) (h : ∀ y, K y ≤ means ms N y)
    (i : L) (a : S) (v : V) :
    K.comp (r.put i a) v ≤ means ms (N.comp (r.put i a)) v :=
  (h _).trans_eq (through _ N (fun t ht => put_sum (hc t ht) i a) v)

end SomeBounds.Decoupling.ExplicitRows
end

-- SlotFamily.lean

/-!
# All simultaneous choices of tests

Represent the current seminorm as a supremum over maps into the
original normed space. A test adds one free choice to the family.
An individual label and observation are fixed across the family.
-/

open Finset MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace SomeBounds.Decoupling.ExplicitRows
open BanachMoments

variable {L S V : Type*} [Fintype L] [Fintype S] [AddCommGroup V] [Module ℝ V]
  {r s : Row L S V} {ms : List (Row L S V)} {N K : Seminorm ℝ V}
variable {E : Type*} [NormedAddCommGroup E] {F : Set (V → E)}

def Represents (N : Seminorm ℝ V) (F : Set (V → E)) :=
  F.Nonempty ∧ ∀ (v : V) (b : ℝ), N v ≤ b ↔ ∀ f ∈ F, ‖f v‖ ≤ b

def individual (r : Row L S V) (i : L) (a : S) (F : Set (V → E)) :=
  {g : V → E | ∃ f ∈ F, g = fun v => f (r.put i a v)}

def testing (r : Row L S V) (F : Set (V → E)) :=
  {g : V → E | ∃ f ∈ F, ∃ u : r.unit, g = fun v => f (r.test u.val v)}

omit [Fintype L] in
lemma fixed_family (r : Row L S V) (h : Represents N F) (i : L) (a : S) :
    Represents (N.comp (r.put i a)) (individual r i a F) := by
  obtain ⟨f,hf⟩ := h.1
  refine ⟨⟨_,f,hf,rfl⟩,fun v b => ?_⟩
  rw [Seminorm.comp_apply,h.2]
  constructor
  · rintro hu _ ⟨g,hg,rfl⟩
    exact hu g hg
  exact fun hu g hg => hu _ ⟨g,hg,rfl⟩

lemma test_family (r : Row L S V) (h : Represents N F) :
    Represents (r.weak N) (testing r F) := by
  obtain ⟨f,hf⟩ := h.1
  have hn : Nonempty r.unit := ⟨⟨fun _ _ => 0,by simp [Row.unit]⟩⟩
  refine ⟨⟨_,f,hf,Classical.choice hn,rfl⟩,fun v b => ?_⟩
  constructor
  · rintro hu _ ⟨g,hg,u,rfl⟩
    exact (h.2 _ b).mp ((weak_test r N u v).trans hu) g hg
  intro hu
  rw [Row.weak_apply]
  exact ciSup_le fun u => (h.2 _ b).mpr fun g hg => hu _ ⟨g,hg,u,rfl⟩

def tested (F : Set (V → E)) (v : V) := sSup ((fun f : V → E => ‖f v‖) '' F)

lemma tested_eq (h : Represents N F) (v : V) : tested F v = N v := by
  have hs := (h.2 v (N v)).mp le_rfl
  have hb : BddAbove ((fun f : V → E => ‖f v‖) '' F) := by
    refine ⟨N v,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact hs f hf
  apply le_antisymm
  · refine csSup_le (h.1.image _) ?_
    rintro _ ⟨f,hf,rfl⟩
    exact hs f hf
  exact (h.2 _ _).mpr fun f hf => le_csSup hb ⟨f,hf,rfl⟩

def integrated : List (Row L S V) → Set (V → E) → V → ℝ
  | [], G, y => tested G y
  | t :: ts, G, y => ∑ x, t.law x * integrated ts G (t.sumMap x y)

lemma integrated_eq (ms : List (Row L S V)) (h : Represents N F) (v : V) :
    integrated ms F v = means ms N v := by
  induction ms generalizing v with
  | nil => exact tested_eq h v
  | cons t ts ih =>
    rw [integrated]
    simp only [ih]
    rfl

end SomeBounds.Decoupling.ExplicitRows
end
