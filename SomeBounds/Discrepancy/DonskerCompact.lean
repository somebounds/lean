import SomeBounds.Discrepancy.DonskerChains
import SomeBounds.Chaining.GenericChaining.MajorizingMeasures

/-!
# Majorizing chains on a bounded empirical image

Approximate each finite subset, then take a pointwise limit of the
arrays of centers in the closure of the image. At the end move the
centers back into the image with arbitrarily small total cost.
-/

noncomputable section
open MeasureTheory Filter Topology Finset Real
open scoped Classical
open MendelsonPartialColoring.Links
open GenericChaining (gaussWidth majorizingConstant majorizingConstant_pos gaussWidth_nonneg
  gaussWidth_sub gaussWidth_mono majorizingChain)
namespace SomeBounds.Discrepancy.DonskerColoring
variable {A : Type*} {n : ℕ} {v : A → Vec n} {B : Vec n}

namespace Compact

private def size (k : ℕ) := if k = 0 then 1 else cap k
private lemma nonempty (k : ℕ) : (univ : Finset (Fin (size k))).Nonempty := by
  have h : 0 < size k := by unfold size; split; exact Nat.one_pos; exact cap_pos _
  exact ⟨⟨0,h⟩,mem_univ _⟩

private abbrev Arrays (v : A → Vec n) :=
  (k : ℕ) → Fin (size k) → ↥(closure (Set.range v))

private def err (a : A) (k : ℕ) (p : Arrays v) :=
  univ.inf' (nonempty k) fun i => dist (v a) (p k i).val

private lemma cont (a : A) (k : ℕ) : Continuous (err (v := v) a k) :=
  Continuous.finset_inf'_apply (f := fun i (p : Arrays v) => dist (v a) (p k i).val)
    (nonempty k) fun _ _ => by fun_prop

private lemma listing (T : Finset (Vec n)) (hT : T.Nonempty)
    (ht : ∀ x ∈ T, x ∈ Set.range v) (m : ℕ) (hc : T.card ≤ m) :
    ∃ p : Fin m → ↥(closure (Set.range v)), ∀ x ∈ T, ∃ i, (p i).val = x := by
  let : Nonempty (↥T) := hT.to_subtype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥T) (β := Fin m)
    (by simpa using hc)
  let r := Function.invFun e
  refine ⟨fun i => ⟨(r i).val, subset_closure (ht _ (r i).property)⟩, fun x hx => ?_⟩
  refine ⟨e ⟨x,hx⟩,?_⟩
  change (Function.invFun e (e (⟨x,hx⟩ : ↥T))).val = x
  rw [Function.leftInverse_invFun e.injective]

private lemma finite_arrays (h : Bornology.IsBounded (Set.range v))
    (T : Finset (Vec n)) (hT : T.Nonempty) (ht : ∀ x ∈ T, x ∈ Set.range v) :
    ∃ p : Arrays v, ∀ a, v a ∈ T → ∀ N,
      ∑ k ∈ range N, w k * err a k p ≤ majorizingConstant * gaussWidth (Set.range v) := by
  let : DecidableEq (Vec n) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨q,hq,hc⟩ := majorizingChain hT
  have lists (k : ℕ) : ∃ p : Fin (size k) → ↥(closure (Set.range v)),
      ∀ x ∈ T.image (q k), ∃ i, (p i).val = x := by
    apply listing _ (hT.image _)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact ht _ (hq.mem k _ hy)
    · unfold size
      split_ifs with hk
      · subst k; exact hq.root.le
      · exact hq.size k
  choose p hp using lists
  refine ⟨p,fun a ha N => ?_⟩
  have hw := gaussWidth_mono hT.to_set (show (T:Set (Vec n)) ⊆ Set.range v from fun z hz => ht z hz) h
  refine le_trans ?_ ((hc _ ha N).trans (mul_le_mul_of_nonneg_left hw majorizingConstant_pos.le))
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (w_pos k).le
  obtain ⟨i,hi⟩ := hp k _ (mem_image_of_mem _ ha)
  change err a k p ≤ dist (v a) (q k (v a))
  unfold err
  exact (inf'_le _ (mem_univ i)).trans (by rw [hi])

private lemma all_arrays [Nonempty A] (h : Bornology.IsBounded (Set.range v)) :
    ∃ p : Arrays v, ∀ a N,
      ∑ k ∈ range N, w k * err a k p ≤ majorizingConstant * gaussWidth (Set.range v) := by
  let : CompactSpace (↥(closure (Set.range v))) := isCompact_iff_compactSpace.mp
    h.isCompact_closure
  let H (a : A × ℕ) : Set (Arrays v) :=
    {p | ∑ k ∈ range a.2, w k * err a.1 k p ≤ majorizingConstant * gaussWidth (Set.range v)}
  have hcl : ∀ a, IsClosed (H a) := by
    intro a
    exact isClosed_le (continuous_finsetSum _ (fun k _ =>
      continuous_const.mul (cont _ _))) continuous_const
  have hf (u : Finset (A × ℕ)) :
      (Set.univ ∩ ⋂ a ∈ u, H a).Nonempty := by
    let a₀ := Classical.arbitrary A
    let T := insert (v a₀) (u.image (fun p => v p.1))
    have ht : ∀ x ∈ T, x ∈ Set.range v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h'
      · exact Set.mem_range_self _
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h'
        exact Set.mem_range_self _
    obtain ⟨p,hp⟩ := finite_arrays h T (insert_nonempty ..) ht
    exact ⟨p,Set.mem_univ _,Set.mem_iInter₂.mpr fun a ha =>
      hp _ (mem_insert_of_mem (mem_image_of_mem _ ha)) _⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty H hcl hf
  exact ⟨p,fun a N => Set.mem_iInter.mp hp (a,N)⟩

private lemma geometric (N : ℕ) (b : ℝ) :
    ∑ k ∈ range N, b / (2:ℝ)^(k+1) = b - b / 2^N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem majorizing [Nonempty A] (h : Bornology.IsBounded (Set.range v))
    {ε : ℝ} (he : 0 < ε) :
    Nonempty (Chain v 0 (majorizingConstant * gaussWidth (Set.range v) + ε)) := by
  obtain ⟨p,hp⟩ := all_arrays h
  have near (k : ℕ) (i : Fin (size k)) : ∃ z ∈ Set.range v,
      dist (p k i).val z < (ε / (2:ℝ)^(k+1))/w k :=
    Metric.mem_closure_iff.mp (p k i).property _ (by have := w_pos k; positivity)
  choose q hq hdist using near
  have nearest (k : ℕ) (a : A) :
      ∃ i, err a k p = dist (v a) (p k i).val := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (nonempty k)
      (fun i => dist (v a) (p k i).val)
    exact ⟨i,hi⟩
  choose r hr using nearest
  refine ⟨⟨fun k => univ.image (q k),?_,?_,?_,fun k a => q k (r k a),
    fun k a => mem_image_of_mem _ (mem_univ _),?_⟩⟩
  · intro k z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact hq k i
  · intro k
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fin,zero_add]
    unfold size
    split_ifs with hk
    · exact cap_pos k
    · exact le_rfl
  · intro _
    have h1 : (univ.image (q 0)).card ≤ 1 := card_image_le.trans
      (by rw [card_univ,Fintype.card_fin]; simp [size])
    exact le_antisymm h1 (card_pos.mpr ((nonempty 0).image _))
  · intro a N
    simp only [zero_add]
    have ht (k : ℕ) : w k * dist (v a) (q k (r k a)) ≤
        w k * err a k p + ε / (2:ℝ)^(k+1) := by
      rw [hr]
      have hw := w_pos k
      have hd := (lt_div_iff₀ hw).mp (hdist k (r k a))
      linarith only [mul_le_mul_of_nonneg_left
        (dist_triangle (v a) (p k (r k a)).val (q k (r k a))) hw.le,hd]
    refine (sum_le_sum fun k (_ : k ∈ range N) => ht k).trans ?_
    rw [sum_add_distrib, geometric]
    exact add_le_add (hp a N) (sub_le_self _ (by positivity))

end Compact

def Chain.drop {b : ℝ} (c : Chain v 0 b) (s : ℕ) : Chain v s b where
  nodes k := c.nodes (s+k)
  mem k := c.mem _
  size k := by simpa using c.size (s+k)
  root h := by subst s; exact c.root rfl
  p k := c.p (s+k)
  approx k := c.approx _
  cost a N := by
    have h := c.cost a (s+N)
    simp only [zero_add] at h
    rw [sum_range_add] at h
    exact le_trans (le_add_of_nonneg_left (sum_nonneg fun k _ =>
      mul_nonneg (w_pos k).le dist_nonneg)) h

lemma bounded_image (hB : ∀ a i, |v a i| ≤ B i) : Bornology.IsBounded (Set.range v) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖B‖,?_⟩
  rintro _ ⟨a,rfl⟩
  have h := rad_mono univ (hB a)
  simpa only [rad,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs] using h

theorem costs_nonempty [Nonempty A] (h : Bornology.IsBounded (Set.range v)) (s : ℕ) :
    (costs v s).Nonempty := by
  obtain ⟨p⟩ := Compact.majorizing h zero_lt_one
  exact ⟨_,add_nonneg (mul_nonneg majorizingConstant_pos.le
    (gaussWidth_nonneg (Set.range_nonempty _) h)) zero_le_one,⟨p.drop s⟩⟩

/-- The rows and their envelope include the factor 1/√n.
The first approximation is reached by one jump from zero. -/
theorem finite_sample (hB : ∀ a i, |v a i| ≤ B i) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) {s : ℕ}
    (hn : (cap (s+2):ℝ) ≤ (1/1048576) * ρ * n) (t : ℕ) (I : Finset (Fin n)) :
    ∃ e, ∀ i, |signed I e (v i)| ≤
      budget n ρ ‖B‖ (gamma v s) (w t * small B ρ) (gamma v t) := by
  rcases isEmpty_or_nonempty A with h | h
  · exact ⟨fun _ => true,fun a => isEmptyElim a⟩
  exact finite_of_costs hB hρ hρ' hn t (costs_nonempty (bounded_image hB) _)
    (costs_nonempty (bounded_image hB) _) I
