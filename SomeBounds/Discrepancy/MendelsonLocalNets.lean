import SomeBounds.Discrepancy.MendelsonGamma
import SomeBounds.Chaining.GenericChaining.MajorizingMeasures

/-!
# Internal nets from finite chains

Talagrand, Upper and Lower Bounds for Stochastic Processes, 2nd ed.,
(2.181)–(2.183), pp. 83–84. The available majorizing theorem gives
finite Euclidean chains. For the finite intersection argument retain only
the label of each representative and its weighted error. This gives a
compact product even when the ambient Hilbert space is infinite dimensional.
Choosing a near-minimal error member in each label costs a factor two
and an arbitrarily small additive error.
-/

noncomputable section
open MeasureTheory Filter Topology Finset Real
open MendelsonPartialColoring.Links
open GenericChaining (majorizingChain majorizingConstant majorizingConstant_pos gaussWidth)
open scoped Classical

namespace SomeBounds.Discrepancy.Mendelson.Local
variable {A E : Type*} [PseudoMetricSpace E] {g : A → E} {B : ℝ}

private def slots (k : ℕ) := if k = 0 then 1 else cap k

private lemma slots_pos (k : ℕ) : 0 < slots k := by
  unfold slots
  split_ifs
  · exact Nat.one_pos
  · have := cap_two k
    omega

private abbrev Code (A : Type*) (B : ℝ) :=
  (k : ℕ) → A → Fin (slots k) × Set.Icc (0 : ℝ) B

private def good (g : A → E) (B : ℝ) (a b : A) (N : ℕ) (p : Code A B) : Prop :=
  (∑ k ∈ range N, (p k a).2.val) ≤ B ∧
    ((p N a).1 = (p N b).1 →
      w N * dist (g a) (g b) ≤ (p N a).2.val + (p N b).2.val)

private lemma closed (a b : A) (N : ℕ) :
    IsClosed {p | good g B a b N p} := by
  have ho : IsOpen {p : Code A B | (p N a).1 = (p N b).1} :=
    (isOpen_discrete {z : Fin (slots N) × Fin (slots N) | z.1 = z.2}).preimage
      (show Continuous fun p : Code A B => ((p N a).1, (p N b).1) by fun_prop)
  have ha : Continuous (fun p : Code A B => ∑ k ∈ range N, (p k a).2.val) :=
    continuous_finsetSum _ fun k _ => by fun_prop
  have hd : Continuous (fun p : Code A B => (p N a).2.val + (p N b).2.val) := by fun_prop
  exact (isClosed_le ha continuous_const).inter (isClosed_imp ho (isClosed_le continuous_const hd))

/-- Every finite portion has an isometric Euclidean realization
whose width pays at most B for a full majorizing chain. -/
def FiniteCost (g : A → E) (B : ℝ) : Prop :=
  ∀ T : Finset A, T.Nonempty → ∃ (d : ℕ) (v : ↥T → GenericChaining.V d),
    (∀ i j, dist (g i.val) (g j.val) = dist (v i) (v j)) ∧
    majorizingConstant * gaussWidth (Set.range v) ≤ B

private lemma finite_code (h : FiniteCost g B)
    (T : Finset A) (ht : T.Nonempty) :
    ∃ p : Code A B, ∀ a ∈ T, ∀ b ∈ T, ∀ N, good g B a b N p := by
  obtain ⟨d, v, hd, hm⟩ := h T ht
  have : Nonempty (↥T) := ht.to_subtype
  let : DecidableEq (GenericChaining.V d) := fun a b => Classical.propDecidable (a = b)
  let S := univ.image v
  have hs : S.Nonempty := univ_nonempty.image _
  obtain ⟨q, hq, hc⟩ := majorizingChain hs
  have eq : (S : Set (GenericChaining.V d)) = Set.range v := by simp [S]
  rw [← eq] at hm
  have card (k : ℕ) : (S.image (q k)).card ≤ slots k := by
    unfold slots
    split_ifs with hk
    · subst k
      exact hq.root.le
    · exact hq.size k
  have embed (k : ℕ) : Nonempty (↥(S.image (q k)) ↪ Fin (slots k)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using card k)
  let e (k : ℕ) := (embed k).some
  let r : A → ↥T := Function.invFun Subtype.val
  have hr (a : A) (ha : a ∈ T) : (r a).val = a :=
    congrArg Subtype.val (Function.leftInverse_invFun Subtype.val_injective (⟨a, ha⟩ : ↥T))
  let z a := v (r a)
  have hz (a : A) : z a ∈ S := mem_image_of_mem _ (mem_univ _)
  let u (k : ℕ) (a : A) := w k * dist (z a) (q k (z a))
  have hu (k : ℕ) (a : A) : 0 ≤ u k a := mul_nonneg (w_pos k).le dist_nonneg
  have ht' (a : A) (N : ℕ) : ∑ k ∈ range N, u k a ≤ B := (hc _ (hz a) N).trans hm
  have hu' (k : ℕ) (a : A) : u k a ≤ B :=
    (single_le_sum (f := fun j => u j a) (fun j _ => hu j a)
      (mem_range.mpr (Nat.lt_succ_self k))).trans (ht' a _)
  let p : Code A B := fun k a =>
    (e k ⟨_, mem_image_of_mem (q k) (hz a)⟩, ⟨u k a, hu k a, hu' k a⟩)
  refine ⟨p, fun a ha b hbt N => ⟨ht' a N, fun he => ?_⟩⟩
  have hq' : q N (z a) = q N (z b) := congrArg Subtype.val ((e N).injective he)
  have he' : dist (g a) (g b) = dist (z a) (z b) := by
    simpa only [hr a ha, hr b hbt, z] using hd (r a) (r b)
  change w N * dist (g a) (g b) ≤ u N a + u N b
  unfold u
  rw [he', hq', ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle_right _ _ _) (w_pos N).le

private lemma all_code [Nonempty A] (h : FiniteCost g B) :
    ∃ p : Code A B, ∀ a b N, good g B a b N p := by
  let H (t : A × A × ℕ) := {p | good g B t.1 t.2.1 t.2.2 p}
  have hf (u : Finset (A × A × ℕ)) : (Set.univ ∩ ⋂ t ∈ u, H t).Nonempty := by
    let T := insert (Classical.arbitrary A) (u.image Prod.fst ∪ u.image (fun t => t.2.1))
    obtain ⟨p, hp⟩ := finite_code h T (insert_nonempty ..)
    refine ⟨p, Set.mem_univ _, Set.mem_iInter₂.mpr fun t ht => ?_⟩
    exact hp _ (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem Prod.fst ht)))
      _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem (fun a => a.2.1) ht))) _
  obtain ⟨p, _, hp⟩ := isCompact_univ.inter_iInter_nonempty H (fun _ => closed ..) hf
  exact ⟨p, fun a b n => Set.mem_iInter.mp hp (a, b, n)⟩


private lemma select [Nonempty A] (p : Code A B) (k : ℕ) (i : Fin (slots k))
    {ε : ℝ} (he : 0 < ε) :
    ∃ b : A, ∀ a, (p k a).1 = i →
      (p k b).1 = i ∧ (p k b).2.val ≤ (p k a).2.val + ε := by
  let S : Set ℝ := {r | ∃ b, (p k b).1 = i ∧ (p k b).2.val = r}
  by_cases h : S.Nonempty
  · have hl : BddBelow S := ⟨0, by rintro _ ⟨b, -, rfl⟩; exact (p k b).2.property.1⟩
    obtain ⟨r, ⟨b, hb, rfl⟩, hr⟩ :=
      exists_lt_of_csInf_lt h (lt_add_of_pos_right (sInf S) he)
    exact ⟨b, fun a ha => ⟨hb, hr.le.trans
      (add_le_add_left (csInf_le hl (show (p k a).2.val ∈ S from ⟨a, ha, rfl⟩)) _)⟩⟩
  exact ⟨Classical.arbitrary A, fun a ha => (h ⟨_, a, ha, rfl⟩).elim⟩

private lemma geometric (N : ℕ) (b : ℝ) :
    ∑ k ∈ range N, b / (2:ℝ)^(k+1) = b - b / 2^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- Pass from uniform finite-subset bounds to internal nets of the
original class, without a compact ambient ball or any separability input. -/
theorem FiniteCost.nets [Nonempty A] (h : FiniteCost g B) (hb : 0 ≤ B)
    {ε : ℝ} (he : 0 < ε) : ∃ c : Nets A, Cost g c 0 (2 * B + ε) := by
  obtain ⟨p, hp⟩ := all_code h
  choose q hq using fun k i => select p k i
    (show 0 < ε / (2:ℝ)^(k+1) by positivity)
  let c : Nets A := {
    nodes := fun k => univ.image (q k)
    size := fun k => card_image_le.trans (by
      rw [card_univ, Fintype.card_fin]
      unfold slots
      split_ifs
      · have := cap_two k
        omega
      · exact le_rfl)
    root := by
      have hz : (univ.image (q 0)).card ≤ 1 := card_image_le.trans (by
        rw [card_univ, Fintype.card_fin]; simp [slots])
      exact le_antisymm hz (card_pos.mpr ⟨_, mem_image_of_mem _ (mem_univ ⟨0, slots_pos 0⟩)⟩)
    p := fun k a => q k (p k a).1
    mem := fun _ _ => mem_image_of_mem _ (mem_univ _) }
  refine ⟨c, by positivity, fun a N => ?_⟩
  simp only [Nat.zero_add]
  have step (k : ℕ) : w k * dist (g a) (g (c.p k a)) ≤
      2 * (p k a).2.val + ε / (2:ℝ)^(k+1) := by
    obtain ⟨hq₁, hq₂⟩ := hq k _ a rfl
    exact ((hp a (c.p k a) k).2 hq₁.symm).trans
      ((add_le_add_right hq₂ _).trans_eq (by ring))
  refine (sum_le_sum fun k (_ : k ∈ range N) => step k).trans ?_
  rw [sum_add_distrib, ← mul_sum, geometric]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp a a N).1 (by norm_num))
    (sub_le_self _ (by positivity))

end SomeBounds.Discrepancy.Mendelson.Local
