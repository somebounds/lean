import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel

/-!
# Structural nested mean models

Fix a reference regime g, possibly dynamic. V m k is the potential outcome at k
after following realized treatment up to (but excluding) m and g thereafter.
The last decision is K, so the last outcome is K+1. All conditional means,
including those defining blips, use the same law throughout a given argument.

In `weighted_identification`, `Target.level` covers weighted mean
exchangeability and `Target.increment` covers weighted parallel trends, each
with its corresponding centered score. Both results take a single balancing
density as given.
Balanced imposes a common arm regression of the relevant switch outcome given
history, treatment, factors and inputs to the weights. A regression conditional
only on history and factors would allow arm-dependent residual means.

Fits.tilt gives a sufficient condition for the original blip parameter to carry
over. Without that step the weighted theorems concern the tilted-law blips.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace RobinsSNMM

variable {Ω : Type*} [M : MeasurableSpace Ω] {K : ℕ}

/-- Pre-treatment information and the current decision. The information available
after a decision is retained in the next history. -/
structure Panel (Ω : Type*) [M : MeasurableSpace Ω] (K : ℕ) where
  hist : ℕ → MeasurableSpace Ω
  A : ℕ → Ω → ℝ
  sub : ∀ m, hist m ⊔ MeasurableSpace.comap (A m) inferInstance ≤ M
  past : ∀ m ≤ K, hist m ⊔ MeasurableSpace.comap (A m) inferInstance ≤ hist (m + 1)

variable (D : Panel Ω K) (P : Measure Ω) (Y : ℕ → Ω → ℝ)
  (V γ : ℕ → ℕ → Ω → ℝ) (m k : ℕ)

/-- Information just after observing A_m. -/
abbrev Panel.post (D : Panel Ω K) (m : ℕ) :=
  D.hist m ⊔ MeasurableSpace.comap (D.A m) inferInstance

theorem Panel.before (D : Panel Ω K) (m : ℕ) : D.hist m ≤ D.post m := le_sup_left

/-- A realization of the switch outcomes from a potential outcome map.
The prefix has length m. The argument g can itself be a decision rule. -/
def switched {G : Type*} (g : G) (potential : (m : ℕ) → (Fin m → ℝ) → G → ℕ → Ω → ℝ)
    (m k : ℕ) (ω : Ω) : ℝ :=
  potential m (fun j => D.A j ω) g k ω

/-- Consistency and finite first moments on the relevant triangle. -/
structure Regular {K : ℕ} (P : Measure Ω) (Y : ℕ → Ω → ℝ) (V : ℕ → ℕ → Ω → ℝ) : Prop where
  consistent : ∀ k ≤ K + 1, Y k =ᵐ[P] V k k
  finite : ∀ m k, m ≤ k → k ≤ K + 1 → Integrable (V m k) P

/-- The conditional effect of delaying the switch by one decision. -/
def blip := P[V (m + 1) k - V m k | D.post m]

/-- Subtract all blips from m through k−1, with an empty sum at m = k. -/
def H := Y k - ∑ j ∈ Ico m k, γ j k

/-- First difference at a fixed switch time, including k = m+1. -/
def ΔH := H Y γ m k - H Y γ m (k - 1)

def ΔV := V m k - V m (k - 1)

variable {D P Y V γ m k}

omit M in
private theorem H_step (hm : m < k) :
    H Y γ m k = H Y γ (m + 1) k - γ m k := by
  have hset : Ico m k = insert m (Ico (m + 1) k) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  unfold H
  rw [hset, sum_insert (by simp)]
  abel

theorem integrable_H (R : Regular (K := K) P Y V) (D : Panel Ω K)
    (hk : k ≤ K + 1) (m : ℕ) : Integrable (H Y (blip D P V) m k) P := by
  have hy := (R.finite k k le_rfl hk).congr (R.consistent k hk).symm
  refine hy.sub ?_
  exact integrable_finsetSum' _ fun _ _ => integrable_condExp

variable [IsFiniteMeasure P]

/-- Project a conditional-mean identity onto earlier information. -/
theorem tower {B C : MeasurableSpace Ω} {X Z : Ω → ℝ}
    (hBC : B ≤ C) (hC : C ≤ M) (h : P[X | C] =ᵐ[P] P[Z | C]) :
    P[X | B] =ᵐ[P] P[Z | B] :=
  (condExp_condExp_of_le hBC hC).symm.trans
    ((condExp_congr_ae h).trans (condExp_condExp_of_le hBC hC))

-- ---- \ref{eq:H-as-Yg} ----
/-- Backward induction. Project the next pseudo-outcome onto today's information,
then subtract the conditional contrast between the two switch times. -/
theorem telescoping (R : Regular (K := K) P Y V) (D : Panel Ω K)
    (hm : m ≤ k) (hk : k ≤ K + 1) :
    P[H Y (blip D P V) m k | D.post m] =ᵐ[P] P[V m k | D.post m] := by
  induction hm using Nat.decreasingInduction with
  | self =>
    simpa [H] using condExp_congr_ae (m := D.post k) (R.consistent k hk)
  | of_succ j hj ih =>
    have hle : D.post j ≤ D.post (j + 1) :=
      (D.past j (by omega)).trans (D.before _)
    have hnext := tower hle (D.sub _) ih
    have hb : P[blip D P V j k | D.post j] = blip D P V j k :=
      condExp_of_stronglyMeasurable (D.sub j) stronglyMeasurable_condExp integrable_condExp
    rw [H_step hj]
    refine (condExp_sub (integrable_H R D hk (j + 1)) integrable_condExp _).trans ?_
    unfold blip at hb
    rw [hb]
    have hd := condExp_sub (R.finite (j + 1) k hj hk) (R.finite j k hj.le hk) (D.post j)
    filter_upwards [hnext, hd] with ω h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, sub_sub_cancel]

theorem telescoping_increment (R : Regular (K := K) P Y V) (D : Panel Ω K)
    (hm : m < k) (hk : k ≤ K + 1) :
    P[ΔH Y (blip D P V) m k | D.post m] =ᵐ[P] P[ΔV V m k | D.post m] := by
  have hl : m ≤ k - 1 := by omega
  have hu : k - 1 ≤ K + 1 := by omega
  exact (condExp_sub (integrable_H R D hk m) (integrable_H R D hu m) _).trans
    (((telescoping R D hm.le hk).sub (telescoping R D hl hu)).trans
      (condExp_sub (R.finite m k hm.le hk) (R.finite m _ hl hu) _).symm)

/-- The same conditional-mean restriction applies to levels or increments. -/
def Exchangeable (D : Panel Ω K) (P : Measure Ω) (m : ℕ) (X : Ω → ℝ) : Prop :=
  P[X | D.post m] =ᵐ[P] P[X | D.hist m]

-- ---- \ref{ass:mean-exch-Yg} ----
theorem sequential_mean (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Exchangeable D P m (V m k)) :
    P[H Y (blip D P V) m k | D.post m] =ᵐ[P] P[V m k | D.hist m] :=
  (telescoping R D hm.le hk).trans h

-- ---- \ref{ass:PT-Yg} ----
theorem parallel_trends (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Exchangeable D P m (ΔV V m k)) :
    P[ΔH Y (blip D P V) m k | D.post m] =ᵐ[P] P[ΔV V m k | D.hist m] :=
  (telescoping_increment R D hm hk).trans h


variable {q ν X Z : Ω → ℝ}

/-- Only the score and its products need be integrable. The baseline can be
any history-measurable function with an integrable product. -/
structure Score (D : Panel Ω K) (P : Measure Ω) (m : ℕ) (X q ν : Ω → ℝ) : Prop where
  observed : StronglyMeasurable[D.post m] q
  baseline : StronglyMeasurable[D.hist m] ν
  finite : Integrable q P
  outcome : Integrable (q * X) P
  nuisance : Integrable (q * ν) P

/-- Exact product of the two conditional errors. Either error may vanish. -/
theorem score_identity (hx : Integrable X P)
    (h : P[X | D.post m] =ᵐ[P] P[Z | D.hist m]) (s : Score D P m X q ν) :
    (∫ ω, q ω * (X ω - ν ω) ∂P) =
      ∫ ω, P[q | D.hist m] ω * (P[Z | D.hist m] ω - ν ω) ∂P := by
  have hb : D.hist m ≤ M := (D.before m).trans (D.sub m)
  have h₁ : P[q * X | D.post m] =ᵐ[P] q * P[Z | D.hist m] :=
    (condExp_mul_of_stronglyMeasurable_left s.observed s.outcome hx).trans
      (EventuallyEq.rfl.mul h)
  have h₂ : Integrable (q * P[Z | D.hist m]) P := integrable_condExp.congr h₁
  have h₃ : P[q * (X - ν) | D.post m] =ᵐ[P] q * (P[Z | D.hist m] - ν) := by
    rw [mul_sub, mul_sub]
    refine (condExp_sub s.outcome s.nuisance _).trans (h₁.sub ?_)
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (D.sub m)
      (s.observed.mul (s.baseline.mono (D.before m))) s.nuisance)
  have h₄ : Integrable (q * (P[Z | D.hist m] - ν)) P := by
    rw [mul_sub]
    exact h₂.sub s.nuisance
  have h₅ := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_condExp.sub s.baseline) h₄ s.finite
  exact (integral_condExp (f := q * (X - ν)) (D.sub m)).symm.trans
    ((integral_congr_ae h₃).trans ((integral_condExp hb).symm.trans (integral_congr_ae h₅)))

theorem orthogonal (hx : Integrable X P)
    (h : P[X | D.post m] =ᵐ[P] P[Z | D.hist m]) (s : Score D P m X q ν)
    (ok : P[q | D.hist m] =ᵐ[P] 0 ∨ P[Z | D.hist m] =ᵐ[P] ν) :
    (∫ ω, q ω * (X ω - ν ω) ∂P) = 0 := by
  rw [score_identity hx h s]
  refine integral_eq_zero_of_ae ?_
  rcases ok with hq | hν
  · filter_upwards [hq] with ω he
    simp [he]
  · filter_upwards [hν] with ω he
    simp [he]

theorem level_moment (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Exchangeable D P m (V m k))
    (s : Score D P m (H Y (blip D P V) m k) q ν) (hq : P[q | D.hist m] =ᵐ[P] 0) :
    (∫ ω, q ω * (H Y (blip D P V) m k ω - ν ω) ∂P) = 0 :=
  orthogonal (integrable_H R D hk m) (sequential_mean R hm hk h) s (.inl hq)

theorem increment_moment (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Exchangeable D P m (ΔV V m k))
    (s : Score D P m (ΔH Y (blip D P V) m k) q ν) (hq : P[q | D.hist m] =ᵐ[P] 0) :
    (∫ ω, q ω * (ΔH Y (blip D P V) m k ω - ν ω) ∂P) = 0 :=
  orthogonal ((integrable_H R D hk m).sub (integrable_H R D (k := k - 1) (by omega) m))
    (parallel_trends R hm hk h) s (.inl hq)


section Tilt

variable {w : Ω → ℝ≥0∞} [IsFiniteMeasure (P.withDensity w)]

/-- Tilting by a density known given S preserves a conditional regression on S.
The proof pulls the density out of the conditional expectation under P. -/
theorem regression_tilt {S : MeasurableSpace Ω} (hs : S ≤ M) (hw : Measurable[S] w)
    (hwf : ∀ᵐ ω ∂P, w ω < ∞) (hx : Integrable X P)
    (hxw : Integrable X (P.withDensity w)) :
    (P.withDensity w)[X | S] =ᵐ[P.withDensity w] P[X | S] := by
  let _ : MeasurableSpace Ω := M
  have hwm := hw.mono hs le_rfl
  have hi : Integrable ((fun ω => (w ω).toReal) * X) P :=
    (integrable_withDensity_iff_integrable_smul' hwm hwf).mp hxw
  have hp := condExp_mul_of_stronglyMeasurable_left hw.ennreal_toReal.stronglyMeasurable hi hx
  have hj : Integrable (P[X | S]) (P.withDensity w) :=
    (integrable_withDensity_iff_integrable_smul' hwm hwf).mpr (integrable_condExp.congr hp)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hs hxw (fun _ _ _ => hj.integrableOn)
    ?_ stronglyMeasurable_condExp.aestronglyMeasurable).symm
  intro s hsm _
  have ht := ae_restrict_of_ae (s := s) hwf
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hwm ht _ (hs _ hsm),
    setIntegral_withDensity_eq_setIntegral_toReal_smul hwm ht _ (hs _ hsm)]
  exact (integral_congr_ae (ae_restrict_of_ae hp.symm)).trans (setIntegral_condExp hs hi hsm)

/-- A given density balances the factor means within each history. The regression
is common to both arms given the factors and any other inputs used to weight.
Conditioning only on history and factors without the arm would be insufficient. -/
def Balanced (D : Panel Ω K) (P : Measure Ω) (w : Ω → ℝ≥0∞) (m : ℕ) (X : Ω → ℝ) : Prop :=
  let Q := P.withDensity w
  ∃ (r : ℕ) (F b : Fin r → Ω → ℝ) (a : Ω → ℝ) (S : MeasurableSpace Ω),
    let _ : MeasurableSpace Ω := M
    D.post m ≤ S ∧ S ≤ M ∧ Measurable[S] w ∧ (∀ᵐ ω ∂P, w ω < ∞) ∧
    Integrable X P ∧ (∀ i, StronglyMeasurable[S] (F i)) ∧
    P[X | S] =ᵐ[P] a + ∑ i, b i * F i ∧
    StronglyMeasurable[D.hist m] a ∧ Integrable a Q ∧
    ∀ i, StronglyMeasurable[D.hist m] (b i) ∧ Integrable (F i) Q ∧
      Integrable (b i * F i) Q ∧ Exchangeable D Q m (F i)

private theorem affine_mean {r : ℕ} {F b : Fin r → Ω → ℝ} {a : Ω → ℝ}
    {S C : MeasurableSpace Ω} (hcs : C ≤ S) (hs : S ≤ M)
    (hreg : P[X | S] =ᵐ[P] a + ∑ i, b i * F i) (ha : StronglyMeasurable[C] a)
    (ia : Integrable a P) (hb : ∀ i, StronglyMeasurable[C] (b i))
    (hf : ∀ i, Integrable (F i) P) (hi : ∀ i, Integrable (b i * F i) P) :
    P[X | C] =ᵐ[P] a + ∑ i, b i * P[F i | C] := by
  have hc := hcs.trans hs
  refine (condExp_condExp_of_le hcs hs).symm.trans ((condExp_congr_ae hreg).trans ?_)
  have hsum := fun i (_ : i ∈ (univ : Finset (Fin r))) => hi i
  refine (condExp_add ia (integrable_finsetSum' _ hsum) C).trans ?_
  rw [condExp_of_stronglyMeasurable hc ha ia]
  refine EventuallyEq.rfl.add ((condExp_finsetSum hsum C).trans ?_)
  have hp := fun i => condExp_mul_of_stronglyMeasurable_left (hb i) (hi i) (hf i)
  filter_upwards [ae_all_iff.mpr hp] with ω h
  simp only [Finset.sum_apply]
  exact sum_congr rfl fun i _ => h i

/-- Balancing the latent means removes the treatment dependence of an affine
regression. Apply this to V m k for levels or ΔV V m k for trends. -/
theorem factor_exchangeability (h : Balanced D P w m X)
    (hxw : Integrable X (P.withDensity w)) : Exchangeable D (P.withDensity w) m X := by
  let Q := P.withDensity w
  obtain ⟨r, F, b, a, S, hpost, hs, hw, hwf, hx, _, hreg, ha, ia, hf⟩ := h
  let _ : MeasurableSpace Ω := M
  have ht : Q[X | S] =ᵐ[Q] a + ∑ i, b i * F i :=
    (regression_tilt hs hw hwf hx hxw).trans ((withDensity_absolutelyContinuous P w).ae_eq hreg)
  have intF := fun i => (hf i).2.1
  have intProd := fun i => (hf i).2.2.1
  have post := affine_mean hpost hs ht (ha.mono (D.before m)) ia
    (fun i => (hf i).1.mono (D.before m)) intF intProd
  have pre := affine_mean ((D.before m).trans hpost) hs ht ha ia
    (fun i => (hf i).1) intF intProd
  refine post.trans (EventuallyEq.trans ?_ pre.symm)
  have he : ∀ i, Q[F i | D.post m] =ᵐ[Q] Q[F i | D.hist m] := fun i => (hf i).2.2.2
  filter_upwards [ae_all_iff.mpr he] with ω hω
  simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, hω]

end Tilt


/-- Choose levels for sequential mean exchangeability and increments for
parallel trends. No restriction on level means is needed in the second case. -/
inductive Target where
  | level
  | increment

def Target.eval (t : Target) (X : ℕ → ℕ → Ω → ℝ) (m k : ℕ) : Ω → ℝ :=
  match t with
  | .level => X m k
  | .increment => ΔV X m k

variable {t : Target} {w : Ω → ℝ≥0∞}

theorem identified_mean (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Exchangeable D P m (t.eval V m k)) :
    P[t.eval (H Y (blip D P V)) m k | D.post m] =ᵐ[P] P[t.eval V m k | D.hist m] := by
  cases t with
  | level => exact sequential_mean R hm hk h
  | increment => exact parallel_trends R hm hk h

omit [IsFiniteMeasure P] in
private theorem eval_integrable (R : Regular (K := K) P Y V) (hm : m < k) (hk : k ≤ K + 1)
    (t : Target) : Integrable (t.eval V m k) P := by
  cases t with
  | level => exact R.finite _ _ hm.le hk
  | increment => exact (R.finite _ _ hm.le hk).sub (R.finite m (k-1) (by omega) (by omega))

theorem weighted_mean [IsFiniteMeasure (P.withDensity w)]
    (R : Regular (K := K) (P.withDensity w) Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Balanced D P w m (t.eval V m k)) :
    (P.withDensity w)[t.eval (H Y (blip D (P.withDensity w) V)) m k | D.post m]
      =ᵐ[P.withDensity w] (P.withDensity w)[t.eval V m k | D.hist m] :=
  identified_mean R hm hk (factor_exchangeability h (eval_integrable R hm hk t))

theorem weighted_moment [IsFiniteMeasure (P.withDensity w)]
    (R : Regular (K := K) (P.withDensity w) Y V) (hm : m < k) (hk : k ≤ K + 1)
    (h : Balanced D P w m (t.eval V m k))
    (s : Score D (P.withDensity w) m
      (t.eval (H Y (blip D (P.withDensity w) V)) m k) q ν)
    (hq : (P.withDensity w)[q | D.hist m] =ᵐ[P.withDensity w] 0) :
    (∫ ω, q ω * (t.eval (H Y (blip D (P.withDensity w) V)) m k ω - ν ω)
      ∂(P.withDensity w)) = 0 := by
  have he := factor_exchangeability h (eval_integrable R hm hk t)
  cases t with
  | level => exact level_moment R hm hk he s hq
  | increment => exact increment_moment R hm hk he s hq


section Linear

variable {p : ℕ} (φ : Fin p → ℕ → ℕ → Ω → ℝ) (ψ : Fin p → ℝ)

/-- Coordinate i of the feature vector may depend on the realized history and arm. -/
def linear (m k : ℕ) (ω : Ω) := ∑ i, φ i m k ω * ψ i

def cumulative (i : Fin p) (m k : ℕ) (ω : Ω) := ∑ j ∈ Ico m k, φ i j k ω

/-- The design for a trend is the difference of the two cumulative designs. -/
def design (t : Target) (i : Fin p) := t.eval (cumulative φ i)

omit M in
private theorem linear_H (m k : ℕ) (ω : Ω) :
    H Y (linear φ ψ) m k ω = Y k ω - ∑ i, cumulative φ i m k ω * ψ i := by
  simp only [H, Pi.sub_apply, Finset.sum_apply, linear, cumulative, sum_mul]
  rw [sum_comm]

omit M in
private theorem linear_eval (t : Target) (m k : ℕ) (ω : Ω) :
    t.eval (H Y (linear φ ψ)) m k ω =
      t.eval (fun _ => Y) m k ω - ∑ i, design φ t i m k ω * ψ i := by
  cases t with
  | level => exact linear_H φ ψ m k ω
  | increment =>
    simp only [Target.eval, ΔV, Pi.sub_apply, linear_H, design, sub_mul, sum_sub_distrib]
    abel

variable {φ ψ}

def Fits (D : Panel Ω K) (P : Measure Ω) (V : ℕ → ℕ → Ω → ℝ)
    (φ : Fin p → ℕ → ℕ → Ω → ℝ) (ψ : Fin p → ℝ) : Prop :=
  ∀ j l, j < l → l ≤ K + 1 → linear φ ψ j l =ᵐ[P] blip D P V j l

omit [IsFiniteMeasure P] in
private theorem Fits.pseudo (fit : Fits D P V φ ψ) (hk : k ≤ K + 1) (m : ℕ) :
    H Y (linear φ ψ) m k =ᵐ[P] H Y (blip D P V) m k := by
  have ha : ∀ᵐ ω ∂P, ∀ j, j < k → linear φ ψ j k ω = blip D P V j k ω :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => fit j k hj hk
  filter_upwards [ha] with ω he
  simp only [H, Pi.sub_apply, Finset.sum_apply]
  exact congrArg (Y k ω - ·) (sum_congr rfl fun j hj => he j (mem_Ico.mp hj).2)

omit [IsFiniteMeasure P] in
private theorem Fits.eval (fit : Fits D P V φ ψ) (hk : k ≤ K + 1) (m : ℕ) (t : Target) :
    t.eval (H Y (linear φ ψ)) m k =ᵐ[P] t.eval (H Y (blip D P V)) m k := by
  cases t with
  | level => exact fit.pseudo hk m
  | increment => exact (fit.pseudo hk m).sub (fit.pseudo (k := k - 1) (by omega) m)


/-- Contribution of a single time pair to one row of the estimating equation. -/
def component (P : Measure Ω) (t : Target) (Y : ℕ → Ω → ℝ)
    (φ : Fin p → ℕ → ℕ → Ω → ℝ) (q ν : Ω → ℝ) (m k : ℕ) (θ : Fin p → ℝ) :=
  ∫ ω, q ω * (t.eval (H Y (linear φ θ)) m k ω - ν ω) ∂P

private theorem component_eq (R : Regular (K := K) P Y V) (fit : Fits D P V φ ψ)
    (hm : m < k) (hk : k ≤ K + 1) (h : Exchangeable D P m (t.eval V m k))
    (s : Score D P m (t.eval (H Y (blip D P V)) m k) q ν)
    (hq : P[q | D.hist m] =ᵐ[P] 0)
    (hi : ∀ i, Integrable (q * design φ t i m k) P) (θ : Fin p → ℝ) :
    component P t Y φ q ν m k θ =
      -∑ i, (∫ ω, q ω * design φ t i m k ω ∂P) * (θ i - ψ i) := by
  let X := t.eval (H Y (blip D P V)) m k
  have hz : (∫ ω, q ω * (X ω - ν ω) ∂P) = 0 := by
    unfold X
    cases t with
    | level => exact level_moment R hm hk h s hq
    | increment => exact increment_moment R hm hk h s hq
  have hx : Integrable (q * (X - ν)) P := by
    rw [mul_sub]
    exact s.outcome.sub s.nuisance
  let f := fun i ω => q ω * design φ t i m k ω * (θ i - ψ i)
  have hf : ∀ i ∈ univ, Integrable (f i) P := fun i _ => (hi i).mul_const _
  calc
    _ = ∫ ω, q ω * (X ω - ν ω) - ∑ i, f i ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [fit.eval (Y := Y) hk m t] with ω he
      unfold X
      rw [← he, linear_eval, linear_eval]
      simp only [f, mul_assoc, mul_sub, sum_sub_distrib, ← mul_sum]
      abel
    _ = _ := by
      change Integrable (fun ω => q ω * (X ω - ν ω)) P at hx
      rw [integral_sub hx (integrable_finsetSum _ hf), hz, zero_sub, integral_finsetSum _ hf]
      exact congrArg Neg.neg (sum_congr rfl fun i _ => integral_mul_const _ _)

variable (P t Y φ) (T : Finset (ℕ × ℕ)) (qv : Fin p → ℕ → ℕ → Ω → ℝ)
  (base : ℕ → ℕ → Ω → ℝ)

/-- Sum over any finite set of time pairs, including the full triangle. -/
def moments (θ : Fin p → ℝ) (a : Fin p) :=
  ∑ u ∈ T, component P t Y φ (qv a u.1 u.2) (base u.1 u.2) u.1 u.2 θ

/-- Cross-moment matrix of instruments and cumulative features. -/
def gram : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a i => ∑ u ∈ T, ∫ ω, qv a u.1 u.2 ω * design φ t i u.1 u.2 ω ∂P

variable {P t Y φ T qv base}

/-- Conditions on the time pairs, instruments, and baseline in the estimating law. -/
structure Equations (D : Panel Ω K) (P : Measure Ω) (t : Target)
    (Y : ℕ → Ω → ℝ) (V : ℕ → ℕ → Ω → ℝ) (φ : Fin p → ℕ → ℕ → Ω → ℝ)
    (T : Finset (ℕ × ℕ)) (qv : Fin p → ℕ → ℕ → Ω → ℝ)
    (base : ℕ → ℕ → Ω → ℝ) : Prop where
  times : ∀ u ∈ T, u.1 < u.2 ∧ u.2 ≤ K + 1
  scores : ∀ a, ∀ u ∈ T, Score D P u.1 (t.eval (H Y (blip D P V)) u.1 u.2)
    (qv a u.1 u.2) (base u.1 u.2)
  centered : ∀ a, ∀ u ∈ T, P[qv a u.1 u.2 | D.hist u.1] =ᵐ[P] 0
  finite : ∀ a, ∀ u ∈ T, ∀ i, Integrable (qv a u.1 u.2 * design φ t i u.1 u.2) P


/-- The full estimating equation is affine with slope minus the Gram matrix. -/
theorem moments_eq (R : Regular (K := K) P Y V) (fit : Fits D P V φ ψ)
    (e : Equations D P t Y V φ T qv base)
    (h : ∀ u ∈ T, Exchangeable D P u.1 (t.eval V u.1 u.2)) (θ : Fin p → ℝ) :
    moments P Y t φ T qv base θ = -((gram P t φ T qv).mulVec (θ - ψ)) := by
  funext a
  unfold moments
  refine (sum_congr rfl fun u hu => component_eq R fit (e.times u hu).1 (e.times u hu).2
    (h u hu) (e.scores a u hu) (e.centered a u hu) (e.finite a u hu) θ).trans ?_
  simp only [sum_neg_distrib, Pi.neg_apply, Matrix.mulVec, dotProduct, gram,
    Matrix.of_apply, Pi.sub_apply, sum_mul]
  rw [sum_comm]

/-- A nonsingular cross-moment matrix identifies the parameter from all rows
together, even if no individual time pair identifies it. -/
theorem linear_identification (R : Regular (K := K) P Y V) (fit : Fits D P V φ ψ)
    (e : Equations D P t Y V φ T qv base)
    (h : ∀ u ∈ T, Exchangeable D P u.1 (t.eval V u.1 u.2))
    (rank : (gram P t φ T qv).det ≠ 0) (θ : Fin p → ℝ) :
    moments P Y t φ T qv base θ = 0 ↔ θ = ψ := by
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr rank))
  rw [moments_eq R fit e h θ, neg_eq_zero]
  constructor
  · intro hz
    exact sub_eq_zero.mp (inj (hz.trans (Matrix.mulVec_zero _).symm))
  · rintro rfl
    rw [sub_self, Matrix.mulVec_zero]

/-- Weighted identification for either target. The same oracle law is used for
all time pairs, for the blips, and for centering the instruments. -/
theorem weighted_identification [IsFiniteMeasure (P.withDensity w)]
    (R : Regular (K := K) (P.withDensity w) Y V) (fit : Fits D (P.withDensity w) V φ ψ)
    (e : Equations D (P.withDensity w) t Y V φ T qv base)
    (h : ∀ u ∈ T, Balanced D P w u.1 (t.eval V u.1 u.2))
    (rank : (gram (P.withDensity w) t φ T qv).det ≠ 0) (θ : Fin p → ℝ) :
    moments (P.withDensity w) Y t φ T qv base θ = 0 ↔ θ = ψ :=
  linear_identification R fit e (fun u hu => factor_exchangeability (h u hu)
    (eval_integrable R (e.times u hu).1 (e.times u hu).2 t)) rank θ

end Linear


omit [IsFiniteMeasure P] in
/-- Consistency transfers by absolute continuity. First moments under the new
law still need checking when the density is unbounded. -/
theorem Regular.tilt (R : Regular (K := K) P Y V)
    (finite : ∀ j l, j ≤ l → l ≤ K + 1 → Integrable (V j l) (P.withDensity w)) :
    Regular (K := K) (P.withDensity w) Y V :=
  ⟨fun j hj => (withDensity_absolutelyContinuous P w).ae_eq (R.consistent j hj), finite⟩

/-- To identify the original parameter, it suffices that revealing the weight
in addition to the observed history and arm does not change any mean blip. -/
theorem Fits.tilt {p : ℕ} {φ : Fin p → ℕ → ℕ → Ω → ℝ} {ψ : Fin p → ℝ} [IsFiniteMeasure (P.withDensity w)]
    (R : Regular (K := K) P Y V) (Rw : Regular (K := K) (P.withDensity w) Y V)
    (fit : Fits D P V φ ψ) (hw : Measurable w) (hwf : ∀ᵐ ω ∂P, w ω < ∞)
    (stable : ∀ j l, j < l → l ≤ K + 1 →
      P[V (j + 1) l - V j l | D.post j ⊔ MeasurableSpace.comap w inferInstance]
        =ᵐ[P] blip D P V j l) :
    Fits D (P.withDensity w) V φ ψ := by
  intro j l hj hl
  let S := D.post j ⊔ MeasurableSpace.comap w inferInstance
  let _ : MeasurableSpace Ω := M
  have hs : S ≤ M := sup_le (D.sub j) (measurable_iff_comap_le.mp hw)
  have hpost : D.post j ≤ S := le_sup_left
  have hsw : Measurable[S] w := measurable_iff_comap_le.mpr le_sup_right
  have h := regression_tilt hs hsw hwf
    ((R.finite _ _ hj hl).sub (R.finite _ _ hj.le hl))
    ((Rw.finite _ _ hj hl).sub (Rw.finite _ _ hj.le hl))
  have ac := withDensity_absolutelyContinuous P w
  have he := h.trans (ac.ae_eq (stable j l hj hl))
  have hi : Integrable (blip D P V j l) (P.withDensity w) := integrable_condExp.congr he
  have hfix : (P.withDensity w)[blip D P V j l | D.post j] = blip D P V j l :=
    condExp_of_stronglyMeasurable (D.sub j) stronglyMeasurable_condExp hi
  exact (ac.ae_eq (fit j l hj hl)).trans ((EventuallyEq.of_eq hfix.symm).trans
    ((condExp_congr_ae he.symm).trans (condExp_condExp_of_le hpost hs)))

end RobinsSNMM
