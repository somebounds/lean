module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Rosenthal's inequality for independent centered real sums

The coordinate laws may differ. For every real exponent `m ≥ 2`, the bound depends
only on `m`, the sum of the variances and the sum of the absolute moments of order `m`.
-/

@[expose] public noncomputable section

universe u

namespace IndependentRowMoments

open MeasureTheory Finset Real
open scoped ENNReal

private theorem binomial_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |u| ≤ 1 → (1+u)^k ≤ 1+(k:ℝ)*u+C*u^2 := by
  induction k with
  | zero => exact ⟨0,le_rfl,fun _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨C,hC,bd⟩ := ih
    refine ⟨2*C+k,by positivity,?_⟩
    intro u hu
    have b := abs_le.mp hu
    rw [pow_succ,Nat.cast_succ]
    apply (mul_le_mul_of_nonneg_right (bd u hu) (by linarith : 0≤1+u)).trans
    nlinarith only [mul_nonneg (mul_nonneg hC (sq_nonneg u)) (sub_nonneg.mpr b.2)]

private theorem unit_power {m : ℝ} (hm : 2≤m) : ∃ C : ℝ, 1≤C ∧ ∀ u : ℝ,
    |1+u|^m ≤ 1+m*u+C*(u^2+|u|^m) := by
  obtain ⟨k,hk⟩ := exists_nat_gt m
  have kp : 0 < (k:ℝ) := by linarith
  let t := m/k
  have tp : 0≤t := div_nonneg (by linarith) kp.le
  have t1 : t≤1 := (div_le_one kp).2 hk.le
  obtain ⟨A,hA,poly⟩ := binomial_bound k
  let C := 1+A+(2:ℝ)^m+m
  have two := rpow_pos_of_pos (by norm_num : (0:ℝ)<2) m
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro u; by_cases hu : |u|≤1
  · have nn : 0≤1+u := by linarith [(abs_le.mp hu).1]
    have base : 0 ≤ (1+u)^k := pow_nonneg nn _
    have h := rpow_one_add_le_one_add_mul_self (s := (1+u)^k-1) (by linarith) tp t1
    have kt : (k:ℝ)*t=m := by dsimp [t];field_simp
    rw [show 1+((1+u)^k-1)=(1+u)^k by ring,←rpow_natCast_mul nn,kt] at h
    rw [abs_of_nonneg nn]
    apply h.trans
    have scaled := mul_le_mul_of_nonneg_left (poly u hu) tp
    have a1 := mul_le_mul_of_nonneg_right t1 (mul_nonneg hA (sq_nonneg u))
    have c1 : A≤C := by dsimp [C];linarith
    have cp : 0≤C := hA.trans c1
    nlinarith only [scaled,a1,congrArg (fun z => z*u) kt,
      mul_nonneg (sub_nonneg.mpr c1) (sq_nonneg u),mul_nonneg cp (rpow_nonneg (abs_nonneg u) m)]
  · have big : 1≤|u| := le_of_not_ge hu
    have abs1 : |1+u| ≤ 2*|u| := (abs_add_le ..).trans (by rw [abs_one];linarith)
    have b := rpow_le_rpow (abs_nonneg _) abs1 (by linarith : 0≤m)
    rw [mul_rpow (by norm_num : (0:ℝ)≤2) (abs_nonneg u)] at b
    have lin : -u ≤ u^2 := by nlinarith [neg_le_abs u,mul_nonneg (abs_nonneg u) (sub_nonneg.mpr big),sq_abs u]
    have c2 : (2:ℝ)^m≤C := by dsimp [C];linarith
    have cm : m≤C := by dsimp [C];linarith
    nlinarith only [b,mul_le_mul_of_nonneg_left lin (show 0≤m by linarith),
      mul_nonneg (sub_nonneg.mpr c2) (rpow_nonneg (abs_nonneg u) m),mul_nonneg (sub_nonneg.mpr cm) (sq_nonneg u)]

/-- A second-order upper bound for the real mth power, valid across zero.
Writing the linear coefficient this way also defines it at y = 0. -/
theorem increment {m : ℝ} (hm : 2≤m) : ∃ C : ℝ, 1≤C ∧ ∀ y x : ℝ,
    |y+x|^m ≤ |y|^m+(|y|^m*m/y)*x+C*(|y|^(m-2)*x^2+|x|^m) := by
  obtain ⟨C,hC,bd⟩ := unit_power hm
  refine ⟨C,hC,?_⟩; intro y x
  by_cases hy : y=0
  · subst y
    simp only [abs_zero,zero_add,zero_rpow (show m≠0 by linarith),zero_mul,zero_div]
    have pos : 0 ≤ (0:ℝ)^(m-2)*x^2 := mul_nonneg (rpow_nonneg (by norm_num) _) (sq_nonneg _)
    nlinarith [mul_nonneg (by linarith : 0≤C) pos,
      mul_nonneg (sub_nonneg.mpr hC) (rpow_nonneg (abs_nonneg x) m)]
  have py := abs_pos.mpr hy
  have mass : |y|^m=|y|^(m-2)*y^2 := by
    rw [←sq_abs y,←Real.rpow_two,←rpow_add py];congr 1;ring
  have yn : |y|^m ≠ 0 := (rpow_pos_of_pos py _).ne'
  have scale := mul_le_mul_of_nonneg_left (bd (x/y)) (rpow_nonneg py.le m)
  have eq : y*(1+x/y)=y+x := by field_simp
  have lhs : |y|^m * |1+x/y|^m=|y+x|^m := by rw [←mul_rpow py.le (abs_nonneg _),←abs_mul,eq]
  have fine : |y|^m*|x/y|^m=|x|^m := by rw [abs_div,div_rpow (abs_nonneg _) py.le];field_simp
  have quad : |y|^m*(x/y)^2=|y|^(m-2)*x^2 := by rw [mass];field_simp
  rw [lhs] at scale
  apply scale.trans_eq
  linear_combination C*quad+C*fine

section
variable {X : Type*} [MeasurableSpace X]

private theorem int_power {P : Measure X} [IsProbabilityMeasure P] {m : ℝ} (hm : 0≤m)
    {u : X → ℝ} (hu : MemLp u (ENNReal.ofReal m) P) : Integrable (fun x => |u x|^m) P := by
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hm] using hu.integrable_norm_rpow'

private theorem two_le_exp {m : ℝ} (hm : 2≤m) : (2:ℝ≥0∞) ≤ ENNReal.ofReal m := by
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hm

private theorem step {m C : ℝ} (hm : 2≤m) (hC : 0≤C)
    (inc : ∀ y x : ℝ, |y+x|^m ≤ |y|^m+(|y|^m*m/y)*x+C*(|y|^(m-2)*x^2+|x|^m))
    (P : Measure X) [IsProbabilityMeasure P] (u : X → ℝ)
    (hu : MemLp u (ENNReal.ofReal m) P) (cen : ∫ x,u x ∂P=0) (y : ℝ) :
    (∫ x,|y+u x|^m ∂P) ≤ (1+C*(∫ x,(u x)^2 ∂P))*|y|^m+
      C*((∫ x,(u x)^2 ∂P)+(∫ x,|u x|^m ∂P)) := by
  have hi := hu.integrable ((by norm_num : (1:ℝ≥0∞)≤2).trans (two_le_exp hm))
  have iv := (hu.mono_exponent (two_le_exp hm)).integrable_sq
  have im := int_power (by linarith : 0≤m) hu
  let a := |y|^m*m/y
  let b := |y|^(m-2)
  have bound : b ≤ 1+|y|^m := by
    rcases le_total |y| 1 with h|h
    · linarith [rpow_le_one (abs_nonneg y) h (show 0≤m-2 by linarith),rpow_nonneg (abs_nonneg y) m]
    · linarith [rpow_le_rpow_of_exponent_le h (show m-2≤m by linarith)]
  have comp := integral_mono_of_nonneg (ae_of_all P fun x => rpow_nonneg (abs_nonneg (y+u x)) m)
    (((integrable_const (|y|^m)).add (hi.const_mul a)).add (((iv.const_mul b).add im).const_mul C))
    (ae_of_all _ fun x => inc y (u x))
  change (∫ x,|y+u x|^m ∂P) ≤ ∫ x,(|y|^m+a*u x)+C*(b*(u x)^2+|u x|^m) ∂P at comp
  have i1 : Integrable (fun x => |y|^m+a*u x) P := (integrable_const _).add (hi.const_mul a)
  have i2 : Integrable (fun x => C*(b*(u x)^2+|u x|^m)) P := ((iv.const_mul b).add im).const_mul C
  rw [integral_add i1 i2,
    integral_add (integrable_const _) (hi.const_mul a),integral_const,integral_const_mul,cen,
    integral_const_mul,integral_add (iv.const_mul b) im,integral_const_mul] at comp
  simp only [probReal_univ,one_smul,mul_zero,add_zero] at comp
  have pos := integral_nonneg (μ := P) (fun x => sq_nonneg (u x))
  nlinarith only [comp,mul_nonneg (mul_nonneg hC pos) (sub_nonneg.mpr bound)]

private theorem iterate {m C : ℝ} (hm : 2≤m) (hC : 0≤C)
    (inc : ∀ y x : ℝ, |y+x|^m ≤ |y|^m+(|y|^m*m/y)*x+C*(|y|^(m-2)*x^2+|x|^m))
    (n : ℕ) (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)] (u : Fin n → X → ℝ)
    (hu : ∀ i, MemLp (u i) (ENNReal.ofReal m) (P i)) (cen : ∀ i, ∫ x,u i x ∂P i=0) :
    1+(∫ z, |∑ i, u i (z i)|^m ∂Measure.pi P) ≤
      exp (C*(∑ i, ∫ x,(u i x)^2 ∂P i))*(1+C*(∑ i, ∫ x, |u i x|^m ∂P i)) := by
  induction n with
  | zero => simp [zero_rpow (show m ≠ 0 by linarith)]
  | succ n ih =>
    let Q i := P (Fin.succ i)
    let v i := u (Fin.succ i)
    let μ := Measure.pi Q
    let T (z : Fin n → X) := ∑ i,v i (z i)
    let V := ∑ i, ∫ x,(v i x)^2 ∂Q i
    let M := ∑ i, ∫ x,|v i x|^m ∂Q i
    let v₀ := ∫ x,(u 0 x)^2 ∂P 0
    let m₀ := ∫ x,|u 0 x|^m ∂P 0
    have h0 : 0≤m := by linarith
    have vpos : 0≤V := sum_nonneg fun i _ => integral_nonneg (fun x => sq_nonneg (v i x))
    have mpos : 0≤M := sum_nonneg fun i _ => integral_nonneg (fun x => rpow_nonneg (abs_nonneg (v i x)) _)
    have vp : 0≤v₀ := integral_nonneg fun x => sq_nonneg _
    have mp : 0≤m₀ := integral_nonneg fun x => rpow_nonneg (abs_nonneg _) _
    have ht : MemLp T (ENNReal.ofReal m) μ := memLp_finsetSum _ fun i _ =>
      (hu i.succ).comp_measurePreserving (measurePreserving_eval Q i)
    have it := int_power h0 ht
    let F (z : X × (Fin n → X)) := |T z.2+u 0 z.1|^m
    have iF : Integrable F ((P 0).prod μ) := int_power h0
      ((ht.comp_measurePreserving measurePreserving_snd).add ((hu 0).comp_measurePreserving measurePreserving_fst))
    have eq : (∫ z, |∑ i, u i (z i)|^m ∂Measure.pi P) = ∫ z, ∫ x, |T z+u 0 x|^m ∂P 0 ∂μ := by
      calc
        _ = ∫ z,F z ∂(P 0).prod μ := by
          rw [← ((measurePreserving_piFinSuccAbove P 0).symm).integral_comp']
          simp [F,T,Q,v,μ,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
            Fin.sum_univ_succ,add_comm]
        _ = _ := integral_prod_symm F iF
    have est : (∫ z, ∫ x, |T z+u 0 x|^m ∂P 0 ∂μ) ≤
        (1+C*v₀)*(∫ z, |T z|^m ∂μ)+C*(v₀+m₀) := by
      have cmp := integral_mono iF.integral_prod_right ((it.const_mul (1+C*v₀)).add (integrable_const (C*(v₀+m₀))))
        (fun z => step hm hC inc (P 0) (u 0) (hu 0) (cen 0) (T z))
      simp only [Pi.add_apply] at cmp
      simpa only [F,integral_add (it.const_mul (1+C*v₀)) (integrable_const _),integral_const_mul,
        integral_const,probReal_univ,one_smul] using cmp
    have past := ih Q v (fun i => hu i.succ) (fun i => cen i.succ)
    change 1+(∫ z,|T z|^m ∂μ) ≤ exp (C*V)*(1+C*M) at past
    rw [eq,Fin.sum_univ_succ,Fin.sum_univ_succ]
    change _ ≤ exp (C*(v₀+V))*(1+C*(m₀+M))
    have e1 : 1 ≤ exp (C*V) := Real.one_le_exp (mul_nonneg hC vpos)
    have e2 : 1 ≤ exp (C*v₀) := Real.one_le_exp (mul_nonneg hC vp)
    have fact : 1+C*v₀ ≤ exp (C*v₀) := by simpa [add_comm] using add_one_le_exp (C*v₀)
    calc
      _ ≤ (1+C*v₀)*(1+(∫ z,|T z|^m ∂μ))+C*m₀ := by linarith only [est]
      _ ≤ (1+C*v₀)*(exp (C*V)*(1+C*M))+C*m₀ := by gcongr
      _ ≤ exp (C*v₀)*(exp (C*V)*(1+C*M))+exp (C*(v₀+V))*(C*m₀) := by
        apply add_le_add (mul_le_mul_of_nonneg_right fact (by positivity))
        exact le_mul_of_one_le_left (mul_nonneg hC mp) (one_le_exp (mul_nonneg hC (add_nonneg vp vpos)))
      _ = _ := by rw [show C*(v₀+V)=C*v₀+C*V by ring,exp_add];ring

end

/-- Rosenthal's moment inequality, with one probability law per coordinate.
The constant is uniform in the array size and in all its laws. -/
theorem independent_moment {m : ℝ} (hm : 2 ≤ m) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {X : Type u} [MeasurableSpace X] {n : ℕ} (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
      (u : Fin n → X → ℝ), (∀ i, MemLp (u i) (ENNReal.ofReal m) (P i)) → (∀ i, ∫ x, u i x ∂P i = 0) →
      (∫ z, |∑ i, u i (z i)| ^ m ∂Measure.pi P) ≤
        K * ((∑ i, ∫ x, (u i x) ^ 2 ∂P i) ^ (m / 2) + ∑ i, ∫ x, |u i x| ^ m ∂P i) := by
  obtain ⟨C,hC,inc⟩ := increment hm
  have cp : 0≤C := by linarith
  let K := exp C*(1+C)
  have ex : 1 ≤ exp C := one_le_exp cp
  have k1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le ex (by linarith)
  have kc : C ≤ K := by
    have H := mul_le_mul_of_nonneg_right ex (show 0≤1+C by linarith)
    dsimp [K];linarith
  refine ⟨K,k1,?_⟩;intro X _ n P inst u hu cen
  let V := ∑ i,∫ x,(u i x)^2 ∂P i
  let M := ∑ i,∫ x,|u i x|^m ∂P i
  have vn : 0≤V := sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg (u i x)
  have mn : 0≤M := sum_nonneg fun i _ => integral_nonneg fun x => rpow_nonneg (abs_nonneg (u i x)) m
  change _ ≤ K*(V^(m/2)+M)
  rcases eq_or_lt_of_le vn with zero|pos
  · have H := iterate hm cp inc n P u hu cen
    change 1+_ ≤ exp (C*V)*(1+C*M) at H
    rw [←zero,mul_zero,Real.exp_zero,one_mul] at H
    rw [←zero,Real.zero_rpow (show m/2≠0 by linarith),zero_add]
    linarith [mul_le_mul_of_nonneg_right kc mn]
  · let l := sqrt V
    have lp : 0<l := sqrt_pos.mpr pos
    have ls : l^2=V := sq_sqrt vn
    let z i x := u i x/l
    have hz i : MemLp (z i) (ENNReal.ofReal m) (P i) := by
      simpa [z,div_eq_inv_mul] using (hu i).const_mul l⁻¹
    have cz i : ∫ x,z i x ∂P i=0 := by simp [z,integral_div,cen i]
    have H := iterate hm cp inc n P z hz cz
    have v2 : (∑ i,∫ x,(z i x)^2 ∂P i)=1 := by
      dsimp [z]; simp_rw [div_pow,integral_div,←sum_div]; change V/l^2=1
      rw [ls,div_self pos.ne']
    have pm : (∑ i,∫ x,|z i x|^m ∂P i)=M/l^m := by
      dsimp [z];simp_rw [abs_div,abs_of_pos lp,div_rpow (abs_nonneg _) lp.le,integral_div,←sum_div]
      rfl
    have eq : (∫ ω,|∑ i,z i (ω i)|^m ∂Measure.pi P)=
        (∫ ω,|∑ i,u i (ω i)|^m ∂Measure.pi P)/l^m := by
      dsimp [z];simp_rw [←sum_div,abs_div,abs_of_pos lp,div_rpow (abs_nonneg _) lp.le,integral_div]
    rw [v2,mul_one,pm,eq] at H
    have lp' := rpow_pos_of_pos lp m
    have weak : (∫ ω,|∑ i,u i (ω i)|^m ∂Measure.pi P)/l^m ≤ exp C*(1+C*(M/l^m)) := by linarith only [H]
    have a := (div_le_iff₀ lp').mp weak
    have id : exp C*(1+C*(M/l^m))*l^m=exp C*(l^m+C*M) := by field_simp
    rw [id] at a
    have leq : l^m=V^(m/2) := by rw [←ls,←rpow_natCast_mul lp.le];congr 1;push_cast;ring
    rw [leq] at a
    apply a.trans
    dsimp only [K]
    nlinarith only [mul_nonneg (mul_nonneg (exp_pos C).le cp) (rpow_nonneg vn (m/2)),mul_nonneg (exp_pos C).le mn]

/-- Rosenthal's inequality in norm form for real exponents. -/
theorem independent_moment_norm {m : ℝ} (hm : 2 ≤ m) : ∃ C : ℝ, 0 < C ∧
    ∀ {X : Type u} [MeasurableSpace X] {n : ℕ} (P : Fin n → Measure X) [∀ i, IsProbabilityMeasure (P i)]
      (u : Fin n → X → ℝ), (∀ i, MemLp (u i) (ENNReal.ofReal m) (P i)) →
      (∀ i, ∫ x, u i x ∂P i = 0) →
      (∫ z, |∑ i, u i (z i)| ^ m ∂Measure.pi P) ^ (1 / m) ≤
        C * (sqrt (∑ i, ∫ x, (u i x) ^ 2 ∂P i) + (∑ i, ∫ x, |u i x| ^ m ∂P i) ^ (1 / m)) := by
  obtain ⟨K,hK,H⟩ := independent_moment.{u} hm
  have kp : 0<K := by linarith
  have mp : 0<m := by linarith
  refine ⟨K^(1/m),rpow_pos_of_pos kp _,?_⟩
  intro X _ n P _ u hu cen
  let V := ∑ i,∫ x,(u i x)^2 ∂P i
  let M := ∑ i,∫ x,|u i x|^m ∂P i
  have vn : 0≤V := sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg (u i x)
  have mn : 0≤M := sum_nonneg fun i _ => integral_nonneg fun x => rpow_nonneg (abs_nonneg (u i x)) _
  have h := rpow_le_rpow (integral_nonneg fun z => rpow_nonneg (abs_nonneg _) _) (H P u hu cen) (one_div_pos.mpr mp).le
  change _ ≤ (K*(V^(m/2)+M))^(1/m) at h
  rw [mul_rpow kp.le (add_nonneg (rpow_nonneg vn _) mn)] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (rpow_nonneg kp.le _))
  have z := rpow_add_rpow_le_add (sqrt_nonneg V) (rpow_nonneg mn (1/m)) (by linarith : 1≤m)
  rw [sqrt_eq_rpow,←rpow_mul vn,←rpow_mul mn,show (1/m)*m=1 by field_simp,rpow_one] at z
  simpa only [sqrt_eq_rpow,show 1/2*m=m/2 by ring] using z

end IndependentRowMoments
