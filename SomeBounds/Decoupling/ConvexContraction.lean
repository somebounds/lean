module

public import Mathlib

/-!
# Contraction of squares for increasing convex losses

Pair signs differing in one coordinate. The contraction decreases the
larger of the paired suprema and their sum. This comparison is preserved
by every increasing convex loss.
-/

@[expose] public noncomputable section
open Finset
open scoped Classical
namespace SomeBounds.Decoupling.SignContraction

private lemma ordered {a b c d : ℝ} {G : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ G) (hm : Monotone G)
    (_h : c ≤ d) (ha : a ≤ d) (hb : b ≤ d) (hs : a+b ≤ c+d) :
    G a + G b ≤ G c + G d := by
  rcases le_or_gt a c with hac | hac
  · exact add_le_add (hm hac) (hm hb)
  have hd : 0 < d-c := sub_pos.mpr (hac.trans_le ha)
  let r := (d-a)/(d-c)
  let s := (a-c)/(d-c)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha) hd.le
  have ht : 0 ≤ s := div_nonneg (sub_nonneg.mpr hac.le) hd.le
  have h1 : r+s=1 := by unfold r s; field_simp; ring
  have h2 := hg.2 (Set.mem_univ c) (Set.mem_univ d) hr ht h1
  have h3 := hg.2 (Set.mem_univ d) (Set.mem_univ c) hr ht h1
  have h4 : r*c+s*d=a := by unfold r s; field_simp; ring
  have h5 : r*d+s*c=c+d-a := by unfold r s; field_simp; ring
  simp only [smul_eq_mul,h4,h5] at h2 h3
  have h6 := hm (show b ≤ c+d-a by linarith)
  nlinarith only [h2,h3,h6,congrArg (fun x => x * (G c + G d)) h1]

lemma pair {a b c d : ℝ} {G : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ G) (hm : Monotone G)
    (ha : a ≤ max c d) (hb : b ≤ max c d) (hs : a+b ≤ c+d) :
    G a + G b ≤ G c + G d := by
  rcases le_total c d with h | h
  · rw [max_eq_right h] at ha hb
    exact ordered hg hm h ha hb hs
  rw [max_eq_left h] at ha hb
  rw [add_comm c d] at hs
  exact (ordered hg hm h ha hb hs).trans_eq (add_comm _ _)

variable {H : Type*} [Finite H] [Nonempty H] {n : ℕ}

def sign (e : Bool) : ℝ := if e then 1 else -1
def signed (u : H → Fin n → ℝ) (e : Fin n → Bool) :=
  ⨆ h, ∑ i, sign (e i) * u h i

private def flipAt (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  let f := fun (e : Fin n → Bool) => Function.update e i (!e i)
  have hf : Function.Involutive f := by
    intro e
    simp [f, Function.update_idem]
  ⟨f, f, hf, hf⟩

private lemma coord {G : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ G) (hm : Monotone G)
    {u w : H → Fin n → ℝ} (i : Fin n)
    (same : ∀ h j, j ≠ i → u h j = w h j)
    (size : ∀ h, |u h i| ≤ |w h i|)
    (dist : ∀ h k, |u h i - u k i| ≤ |w h i - w k i|) :
    ∑ e, G (signed u e) ≤ ∑ e, G (signed w e) := by
  have both (e : Fin n → Bool) :
      G (signed u e) + G (signed u (flipAt i e)) ≤ G (signed w e) + G (signed w (flipAt i e)) := by
    let R h := ∑ j ∈ univ.erase i, sign (e j) * w h j
    let s := sign (e i)
    have hsign : |s| = 1 := by unfold s sign; split <;> norm_num
    have split (v : H → Fin n → ℝ) (hv : ∀ h j, j ≠ i → v h j = w h j) :
        signed v e = (⨆ h, R h + s*v h i) ∧
        signed v (flipAt i e) = (⨆ h, R h - s*v h i) := by
      constructor <;> unfold signed <;> congr 1 <;> funext h <;>
        rw [← sum_erase_add _ _ (mem_univ i)]
      · exact congrArg (· + s*v h i) (sum_congr rfl fun j hj => by rw [hv h j (mem_erase.mp hj).1])
      · have hi : sign (flipAt i e i) = -s := by
          change sign (Function.update e i (!e i) i) = -sign (e i)
          rw [Function.update_self]
          cases e i <;> norm_num [sign]
        rw [hi,neg_mul,sub_eq_add_neg]
        refine congrArg (· + -(s*v h i)) (sum_congr rfl fun j hj => ?_)
        have hn := (mem_erase.mp hj).1
        rw [hv h j hn,show flipAt i e j = e j from Function.update_of_ne hn _ _]
    obtain ⟨h₁,h₂⟩ := split u same
    obtain ⟨h₃,h₄⟩ := split w (fun _ _ _ => rfl)
    let c := signed w e
    let d := signed w (flipAt i e)
    have plus (h) : R h + s*w h i ≤ c := by
      unfold c
      rw [h₃]
      exact le_ciSup (f := fun h => R h + s*w h i) (Finite.bddAbove_range _) h
    have minus (h) : R h - s*w h i ≤ d := by
      unfold d
      rw [h₄]
      exact le_ciSup (f := fun h => R h - s*w h i) (Finite.bddAbove_range _) h
    have single (h) : R h + |s*u h i| ≤ max c d := by
      have hs : |s*u h i| ≤ |s*w h i| := by
        rw [abs_mul,abs_mul,hsign,one_mul,one_mul]
        exact size h
      apply le_trans (add_le_add le_rfl hs)
      rcases le_total 0 (s*w h i) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        exact (plus h).trans (le_max_left _ _)
      · rw [abs_of_nonpos hneg,← sub_eq_add_neg]
        exact (minus h).trans (le_max_right _ _)
    rw [h₁,h₂]
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun h => R h + s*u h i)
    obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := fun h => R h - s*u h i)
    rw [← hj,← hk]
    refine pair hg hm ((add_le_add le_rfl (le_abs_self _)).trans (single j))
      ((sub_le_iff_le_add.mpr (by linarith [single k,neg_le_abs (s*u k i)]))) ?_
    have hh : s*(u j i-u k i) ≤ |s*(w j i-w k i)| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_mul,hsign,one_mul,one_mul]
      exact dist j k
    change _ ≤ c+d
    rcases le_total 0 (s*(w j i-w k i)) with hl | hl
    · rw [abs_of_nonneg hl] at hh
      linarith only [hh,plus j,minus k]
    · rw [abs_of_nonpos hl] at hh
      linarith only [hh,plus k,minus j]
  have h := sum_le_sum (s := univ) fun e _ => both e
  rw [sum_add_distrib,sum_add_distrib,(flipAt i).sum_comp (fun e => G (signed u e)),(flipAt i).sum_comp (fun e => G (signed w e))] at h
  linarith only [h]

theorem squares {G : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ G) (hm : Monotone G)
    {u : H → Fin n → ℝ} {B : ℝ} (hb : 0 ≤ B) (hu : ∀ h i, |u h i| ≤ B) :
    (∑ e, G (signed (fun h i => (u h i)^2) e)) ≤ ∑ e, G (2*B * signed u e) := by
  let w := fun (S : Finset (Fin n)) h i => if i ∈ S then (u h i)^2 else 2*B * u h i
  have aux (S) : (∑ e, G (signed (w S) e)) ≤ ∑ e, G (signed (w ∅) e) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i S hi ih =>
      refine le_trans (coord hg hm i ?_ ?_ ?_) ih
      · intro h j hj
        simp [w,hj]
      · intro h
        simp only [w,mem_insert_self,ite_true,hi,ite_false,abs_pow,abs_mul,
          abs_of_nonneg (show 0 ≤ 2*B by positivity)]
        nlinarith [hu h i,abs_nonneg (u h i)]
      · intro h k
        simp only [w,mem_insert_self,ite_true,hi,ite_false,← mul_sub,sq_sub_sq,
          abs_mul,abs_of_nonneg (show 0 ≤ 2*B by positivity)]
        exact mul_le_mul_of_nonneg_right
          ((abs_add_le _ _).trans (by linarith [hu h i, hu k i])) (abs_nonneg _)
  have scale (e) : signed (w ∅) e = 2*B * signed u e := by
    unfold signed
    rw [Real.mul_iSup_of_nonneg (by positivity)]
    congr 1
    funext h
    simp only [w,notMem_empty,ite_false,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h := aux univ
  simp only [scale,w,mem_univ,ite_true] at h
  exact h

end SomeBounds.Decoupling.SignContraction

end
