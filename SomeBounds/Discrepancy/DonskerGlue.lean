import SomeBounds.Discrepancy.DonskerCompact

/-!
# Gluing chains from a finite cover
The distance defining the cover is the population distance. The
Gaussian process and the chains both use the sample distance.
-/
noncomputable section
open MeasureTheory Filter Topology Finset Real
open scoped Classical
open MendelsonPartialColoring.Links
open GenericChaining (gaussWidth majorizingConstant majorizingConstant_pos gaussWidth_nonneg
  gaussWidth_sub gaussWidth_mono)
namespace SomeBounds.Discrepancy.DonskerColoring
variable {A : Type*} {n : ℕ} {v : A → Vec n} {s : ℕ} {b : ℝ}

private lemma glue (J : Finset A) (u : A → A → Vec n)
    (mem : ∀ j a, u j a ∈ Set.range v)
    (hit : ∀ a, ∃ j ∈ J, u j a = v a)
    (card : J.card ≤ cap s) (c : ∀ j, Chain (u j) s b) :
    Nonempty (Chain v (s+1) (√2*b)) := by
  choose r hr he using hit
  refine ⟨⟨fun k => J.biUnion (fun j => (c j).nodes k),?_,?_,
    fun h => by omega,fun k a => (c (r a)).p k a,?_,?_⟩⟩
  · intro k x hx
    obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨a,rfl⟩ := (c j).mem k x hx
    exact mem j a
  · intro k
    rw [show s+1+k = (s+k)+1 by omega,cap_step]
    refine (card_biUnion_le_card_mul _ _ (cap (s+k)) (fun j _ => (c j).size k)).trans ?_
    exact Nat.mul_le_mul_right _ (card.trans (cap_mono (by omega)))
  · intro k a
    exact mem_biUnion.mpr ⟨r a,hr a,(c (r a)).approx _ _⟩
  · intro a N
    have h := mul_le_mul_of_nonneg_left ((c (r a)).cost a N) (sqrt_nonneg 2)
    rw [mul_sum] at h
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) h
    rw [he,show s+1+k = s+k+1 by omega,w_step]
    ring

def localRows (v : A → Vec n) (R : A → A → Prop) : Set (Vec n) :=
  {z | ∃ a b, R a b ∧ v a - v b = z}

theorem local_bounded (hv : Bornology.IsBounded (Set.range v)) (R : A → A → Prop) :
    Bornology.IsBounded (localRows v R) := by
  obtain ⟨d,hd⟩ := hv.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨d+d,?_⟩
  rintro _ ⟨a,b,_,rfl⟩
  exact (norm_sub_le _ _).trans
    (add_le_add (hd _ (Set.mem_range_self a)) (hd _ (Set.mem_range_self b)))

/-- The same upper bound works on every cell. Translation cancels
the value at the center before invoking monotonicity of Gaussian width. -/
theorem tail_of_cover [Nonempty A] (hv : Bornology.IsBounded (Set.range v))
    (R : A → A → Prop) (refl : ∀ a, R a a) (J : Finset A)
    (cov : ∀ a, ∃ j ∈ J, R a j) (card : J.card ≤ cap s) :
    gamma v (s+1) ≤ √2 * majorizingConstant * gaussWidth (localRows v R) := by
  let u (j a : A) := if R a j then v a else v j
  have mem (j a) : u j a ∈ Set.range v := by
    unfold u
    split <;> exact Set.mem_range_self _
  have hit (a) : ∃ j ∈ J, u j a = v a := by
    obtain ⟨j,hj,h⟩ := cov a
    exact ⟨j,hj,by simp [u,h]⟩
  have sub (j : A) : Set.range (u j) ⊆ Set.range v := by
    rintro _ ⟨a,rfl⟩
    exact mem j a
  have loc := local_bounded hv R
  let a₀ := Classical.arbitrary A
  have hw := gaussWidth_nonneg (show (localRows v R).Nonempty from
    ⟨_,a₀,a₀,refl a₀,rfl⟩) loc
  have width (j : A) : gaussWidth (Set.range (u j)) ≤ gaussWidth (localRows v R) := by
    rw [← gaussWidth_sub (Set.range_nonempty _) (hv.subset (sub j)) (v j)]
    refine gaussWidth_mono ((Set.range_nonempty _).image _) ?_ loc
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    by_cases h : R a j
    · exact ⟨a,j,h,by simp [u,h]⟩
    · exact ⟨j,j,refl j,by simp [u,h]⟩
  apply le_of_forall_pos_le_add
  intro ε he
  let b := majorizingConstant * gaussWidth (localRows v R) + ε/2
  have hc (j) : Nonempty (Chain (u j) s b) := by
    obtain ⟨c⟩ := Compact.majorizing (hv.subset (sub j)) (half_pos he)
    let q := c.drop s
    refine ⟨⟨q.nodes,q.mem,q.size,q.root,q.p,q.approx,fun a N => (q.cost a N).trans ?_⟩⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (width j) majorizingConstant_pos.le) le_rfl
  obtain ⟨p⟩ := glue J u mem hit card (fun j => (hc j).some)
  have hm := majorizingConstant_pos
  refine (gamma_le (by unfold b; positivity) p).trans ?_
  unfold b
  linarith only [mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num [sqrt_le_iff]) he.le]

end SomeBounds.Discrepancy.DonskerColoring
