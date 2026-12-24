module

public import Mathlib
import all SomeBounds.Discrepancy.GramSchmidtWalk

/-!
# Two balanced rows and subgaussian signs

Follow the three-coordinate walk in the rounding supplement. The
endpoints and the mixture of their laws are the same as in the
Gram–Schmidt walk. Only the direction and the potential change.
-/

@[expose] public noncomputable section
open Finset Real
open scoped Classical
namespace GramSchmidtWalk.TwoRows

variable {ι : Type*}

/-- Three factors may vary. The remaining weight is assigned to 1. -/
private lemma three_factors (S : Finset ι) (hc : S.card ≤ 3)
    (a : ι → ℝ) (ha : ∀ i ∈ S, 0 < a i) :
    3 * exp ((∑ i ∈ S, log (a i))/3) ≤ (∑ i ∈ S, a i) + (3 - (S.card:ℝ)) := by
  let r := exp ((∑ i ∈ S, log (a i))/3)
  have hr : 0 < r := exp_pos _
  have he : 3 * log r = ∑ i ∈ S, log (a i) := by
    unfold r
    rw [log_exp]
    ring
  have h (i) (hi : i ∈ S) : log (a i) - log r ≤ a i/r - 1 := by
    rw [← log_div (ha i hi).ne' hr.ne']
    exact log_le_sub_one_of_pos (div_pos (ha i hi) hr)
  have h1 := log_le_sub_one_of_pos (one_div_pos.mpr hr)
  rw [log_div one_ne_zero hr.ne',log_one] at h1
  have h2 := sum_le_sum h
  rw [sum_sub_distrib,sum_sub_distrib,← sum_div,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h2
  have h3 : 0 ≤ (3:ℝ)-S.card := sub_nonneg.mpr (by exact_mod_cast hc)
  have hh : 3 ≤ ((∑ i ∈ S, a i) + (3 - (S.card:ℝ))) / r := by
    rw [add_div,show (3-(S.card:ℝ))/r=(3-(S.card:ℝ))*(1/r) by ring]
    linarith only [he,h2,mul_le_mul_of_nonneg_left h1 h3]
  exact (le_div_iff₀ hr).mp hh

private def G (I : Finset ι) (x t : ι → ℝ) :=
  exp ((∑ i ∈ I, log (moment (x i) (3*t i))) / 3)

private def ratio (x y t : ι → ℝ) (i : ι) :=
  moment (y i) (3*t i) / moment (x i) (3*t i)

private lemma ratio_bound {I S : Finset ι} {x y : ι → ℝ}
    (hx : ∀ i ∈ I, |x i| ≤ 1) (hy : ∀ i ∈ I, |y i| ≤ 1)
    (hs : S ⊆ I) (hc : S.card ≤ 3) (he : ∀ i ∈ I, i ∉ S → y i = x i) (t : ι → ℝ) :
    3 * (G I y t / G I x t) ≤ (∑ i ∈ S, ratio x y t i) + (3 - (S.card:ℝ)) := by
  have hp (i) (hi : i ∈ S) : 0 < ratio x y t i :=
    div_pos (moment_pos (hy i (hs hi)) _) (moment_pos (hx i (hs hi)) _)
  have ht : ∑ i ∈ S, log (ratio x y t i) =
      (∑ i ∈ I, log (moment (y i) (3*t i))) - ∑ i ∈ I, log (moment (x i) (3*t i)) := by
    rw [← sum_sub_distrib]
    refine (sum_congr rfl fun i hi => log_div (moment_pos (hy i (hs hi)) _).ne'
      (moment_pos (hx i (hs hi)) _).ne').trans ?_
    exact sum_subset hs fun i hi h => by rw [he i hi h, sub_self]
  have h := three_factors S hc (ratio x y t) hp
  rw [ht,sub_div,exp_sub] at h
  exact h

private lemma concavity {I S : Finset ι} {x d : ι → ℝ} {r s α β : ℝ}
    (hx : ∀ i ∈ I, |x i| ≤ 1) (hr : ∀ i ∈ I, |move x d r i| ≤ 1)
    (hs : ∀ i ∈ I, |move x d s i| ≤ 1)
    (hS : S ⊆ I) (hc : S.card ≤ 3) (hd : ∀ i ∈ I, i ∉ S → d i = 0)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hw : α+β=1) (hz : α*r+β*s=0) (t : ι → ℝ) :
    α * G I (move x d r) t + β * G I (move x d s) t ≤ G I x t := by
  have he (u : ℝ) (i) (hi : i ∈ I) (h : i ∉ S) : move x d u i = x i := by
    simp [move,hd i hi h]
  have hu := ratio_bound hx hr hS hc (he r) t
  have hv := ratio_bound hx hs hS hc (he s) t
  have hm (i) (hi : i ∈ S) :
      α * ratio x (move x d r) t i + β * ratio x (move x d s) t i = 1 := by
    unfold ratio
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_eq_iff (moment_pos (hx i (hS hi)) _).ne']
    calc
      _ = (α + β) * moment (x i) (3*t i) +
          (α*r+β*s) * d i * ((exp (3*t i) - exp (-(3*t i)))/2) := by
        unfold move moment
        ring
      _ = _ := by rw [hw,hz];ring
  have hsum := sum_congr rfl hm
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul] at hsum
  have hh : (α * G I (move x d r) t + β * G I (move x d s) t) / G I x t ≤ 1 := by
    rw [add_div,mul_div_assoc,mul_div_assoc]
    linarith only [hsum,mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb,
      congrArg (fun y => y * (3 - (S.card:ℝ))) hw]
  exact (div_le_one (exp_pos _)).mp hh

private lemma start (I : Finset ι) (t : ι → ℝ) :
    G I 0 t ≤ exp (3/2 * ∑ i ∈ I, t i ^ 2) := by
  apply exp_le_exp.mpr
  have h (i : ι) : log (moment 0 (3*t i)) ≤ (9/2)* t i^2 := by
    have he : moment 0 (3*t i) = cosh (3*t i) := by rw [cosh_eq,moment];ring
    rw [he]
    have h := log_le_log (cosh_pos _) (cosh_le_exp_half_sq (3*t i))
    rw [log_exp] at h
    linarith
  have hs := sum_le_sum fun i (_ : i ∈ I) => h i
  rw [← mul_sum] at hs
  simp only [Pi.zero_apply]
  linarith

/-- When there are at least three live indices, choose a nontrivial
linear dependence among three of the two-dimensional columns. -/
private lemma direction {I : Finset ι} {x : ι → ℝ} (u : Bool → ι → ℝ)
    (hl : (live I x).Nonempty) :
    ∃ S ⊆ live I x, S.card ≤ 3 ∧ ∃ d : ι → ℝ,
      (∀ i ∈ I, i ∉ S → d i = 0) ∧ (∃ i ∈ I, d i ≠ 0) ∧
      (3 ≤ (live I x).card → ∀ k, ∑ i ∈ I, d i * u k i = 0) := by
  by_cases h : 3 ≤ (live I x).card
  · obtain ⟨S,hS,hc⟩ := exists_subset_card_eq h
    let v (i : ι) (k : Bool) := u k i
    have hn : ¬ LinearIndepOn ℝ v (S:Set ι) := by
      intro hi
      have hh := LinearIndependent.fintype_card_le_finrank hi
      simp [hc] at hh
    obtain ⟨d,hd,i,hi,hdi⟩ := not_linearIndepOn_finset_iff.mp hn
    refine ⟨S,hS,hc.le,fun j => if j ∈ S then d j else 0,fun j _ hj => by simp [hj],
      ⟨i,(mem_filter.mp (hS hi)).1,by simpa [hi] using hdi⟩,fun _ k => ?_⟩
    have hsub : S ⊆ I := hS.trans (filter_subset ..)
    rw [← sum_subset hsub (f := fun j => (if j ∈ S then d j else 0) * u k j)
      (fun j _ hj => by simp [hj])]
    have hk := congrFun hd k
    rw [Finset.sum_apply] at hk
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hk
    exact (sum_congr rfl fun j hj => by simp [hj,v]).trans hk
  · obtain ⟨i,hi⟩ := hl
    refine ⟨{i},singleton_subset_iff.mpr hi,by simp,fun j => if j = i then 1 else 0,
      fun j _ hj => by simp [show j ≠ i by simpa using hj],
      ⟨i,(mem_filter.mp hi).1,by simp⟩,fun g => (h g).elim⟩

private def σ (e : ι → Bool) (i : ι) : ℝ := if e i then 1 else -1

private def Good (I : Finset ι) (u : Bool → ι → ℝ) (x : ι → ℝ) (e : ι → Bool) :=
  (∀ i ∈ I, |x i| = 1 → σ e i = x i) ∧
  ∀ k, |(∑ i ∈ I, σ e i * u k i) - (∑ i ∈ I, x i * u k i)| ≤ 4

/-- Only moves starting with at most two live coordinates can cause
any error. Compare the final signs directly to the state at that time. -/
private lemma good_step {I S : Finset ι} {u : Bool → ι → ℝ} {x d : ι → ℝ}
    (hu : ∀ k, ∀ i ∈ I, |u k i| ≤ 1) (hx : ∀ i ∈ I, |x i| ≤ 1)
    (hS : S ⊆ live I x) (hd : ∀ i ∈ I, i ∉ S → d i = 0)
    (hz : 3 ≤ (live I x).card → ∀ k, ∑ i ∈ I, d i * u k i = 0)
    (s : ℝ) (e : ι → Bool) (he : Good I u (move x d s) e) :
    Good I u x e := by
  have fixed (i) (hi : i ∈ I) (hb : |x i| = 1) : σ e i = x i := by
    have hni : i ∉ S := fun h => (mem_filter.mp (hS h)).2.ne hb
    have eq : move x d s i = x i := by simp [move,hd i hi hni]
    exact (he.1 i hi (by rwa [eq])).trans eq
  refine ⟨fixed,fun k => ?_⟩
  by_cases hc : 3 ≤ (live I x).card
  · have h := he.2 k
    rw [step_mean (hz hc k),mul_zero,add_zero] at h
    exact h
  · rw [← sum_sub_distrib]
    have h0 (i) (hi : i ∈ I) (hn : i ∉ live I x) :
        σ e i * u k i - x i * u k i = 0 := by
      have hb := (hx i hi).eq_or_lt.resolve_right fun hl => hn (mem_filter.mpr ⟨hi,hl⟩)
      rw [fixed i hi hb,sub_self]
    rw [← sum_subset (show live I x ⊆ I from filter_subset ..) h0]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have le (i) (hi : i ∈ live I x) : |σ e i * u k i - x i * u k i| ≤ 2 := by
      have hi' := (mem_filter.mp hi).1
      rw [← sub_mul,abs_mul]
      have hb : |σ e i| = 1 := by unfold σ;split <;> norm_num
      have h := abs_sub (σ e i) (x i)
      exact (mul_le_of_le_one_right (abs_nonneg _) (hu k i hi')).trans
        (by linarith [hx i hi'])
    have ht := sum_le_card_nsmul _ _ _ le
    rw [nsmul_eq_mul] at ht
    have h' : ((live I x).card:ℝ) ≤ 2 := by
      exact_mod_cast (show (live I x).card ≤ 2 by omega)
    linarith

variable [Fintype ι]

private def Law (I : Finset ι) (u : Bool → ι → ℝ) (x : ι → ℝ) :=
  ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
    (∀ e, μ e ≠ 0 → Good I u x e) ∧ ∀ t, mgf I μ t ≤ G I x t

private lemma done {I : Finset ι} {x : ι → ℝ} (u : Bool → ι → ℝ)
    (hx : ∀ i ∈ I, |x i| ≤ 1) (h : ¬(live I x).Nonempty) : Law I u x := by
  let e : ι → Bool := fun i => decide (x i = 1)
  have hb (i) (hi : i ∈ I) : |x i| = 1 :=
    (hx i hi).eq_or_lt.resolve_right fun hl => h ⟨i,mem_filter.mpr ⟨hi,hl⟩⟩
  have he (i) (hi : i ∈ I) : σ e i = x i := by
    rcases eq_or_eq_neg_of_abs_eq (hb i hi) with h₁|h₁ <;> norm_num [σ,e,h₁]
  refine ⟨fun b => if b = e then 1 else 0, fun b => by dsimp only; split <;> norm_num,by simp,?_,?_⟩
  · intro b h
    have hbe : b = e := by simpa using h
    subst b
    refine ⟨fun i hi _ => he i hi,fun k => ?_⟩
    have heq := sum_congr (s₁ := I) (s₂ := I) rfl
      (fun i hi => congrArg (· * u k i) (he i hi))
    rw [heq,sub_self,abs_zero]
    norm_num
  · intro t
    simp only [mgf, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    apply exp_le_exp.mpr
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    rw [moment_boundary (hb i hi), log_exp]
    have eq := he i hi
    unfold σ at eq
    split_ifs at eq ⊢ <;> rw [← eq] <;> exact le_of_eq (by ring)

private lemma walk {I : Finset ι} {u : Bool → ι → ℝ} (hu : ∀ k, ∀ i ∈ I, |u k i| ≤ 1)
    (x : ι → ℝ) (hx : ∀ i ∈ I, |x i| ≤ 1) : Law I u x := by
  by_cases hl : (live I x).Nonempty
  · obtain ⟨S,hS,hc,d,hd,hm,hz⟩ := direction u hl
    have hd' (i) (hi : i ∈ I) (hne : d i ≠ 0) : |x i| < 1 :=
      (mem_filter.mp (hS (Classical.byContradiction fun h => hne (hd i hi h)))).2
    obtain ⟨r,s,hr,hs,hxr,hr',hxs,hs'⟩ := endpoints hx hd' hm
    obtain ⟨α,β,ha,hb,hw,he⟩ := weights hr hs
    obtain ⟨μ,hμ,mμ,pμ,tμ⟩ := walk hu _ hxr
    obtain ⟨ν,hν,mν,pν,tν⟩ := walk hu _ hxs
    refine ⟨fun e => α * μ e + β * ν e,fun e => add_nonneg
      (mul_nonneg ha (hμ e)) (mul_nonneg hb (hν e)),?_,?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum,mμ,mν,mul_one,mul_one,hw]
    · intro e h
      by_cases hm : μ e = 0
      · have hn : ν e ≠ 0 := fun h' => h (by simp [hm,h'])
        exact good_step hu hx hS hd hz s e (pν e hn)
      · exact good_step hu hx hS hd hz r e (pμ e hm)
    · intro t
      rw [mix_mgf]
      exact (add_le_add (mul_le_mul_of_nonneg_left (tμ t) ha)
        (mul_le_mul_of_nonneg_left (tν t) hb)).trans
        (concavity hx hxr hxs (hS.trans (filter_subset ..)) hc hd ha hb hw he t)
  · exact done u hx hl
termination_by (live I x).card
decreasing_by
  · exact card_lt_card hr'
  · exact card_lt_card hs'

/-- One law balances both rows on its support and has the moment bound
of the paper for every test vector. -/
theorem tail_coloring (I : Finset ι) (u : Bool → ι → ℝ)
    (hu : ∀ k, ∀ i ∈ I, |u k i| ≤ 1) :
    ∃ μ : (ι → Bool) → ℝ, (∀ e, 0 ≤ μ e) ∧ (∑ e, μ e) = 1 ∧
      (∀ e, μ e ≠ 0 → ∀ k, |∑ i ∈ I, (if e i then (1:ℝ) else -1) * u k i| ≤ 4) ∧
      ∀ t : ι → ℝ, (∑ e, μ e * exp (∑ i ∈ I, (if e i then (1:ℝ) else -1) * t i)) ≤
        exp (3/2 * ∑ i ∈ I, (t i)^2) := by
  obtain ⟨μ,hμ,mμ,pμ,tμ⟩ := walk hu 0 (by simp)
  refine ⟨μ,hμ,mμ,fun e he k => ?_,fun t => (tμ t).trans (start I t)⟩
  simpa only [σ,Pi.zero_apply,zero_mul,sum_const_zero,sub_zero] using (pμ e he).2 k

end GramSchmidtWalk.TwoRows
