import SomeBounds.Decoupling.TableTransfer.GLower
import SomeBounds.Decoupling.TableTransfer.GSum

/-!
# Verification of the two perturbation estimates in the induction step
-/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal Topology BigOperators
noncomputable section
namespace SomeBounds.Decoupling.Contraction
open GaussianMeasure GaussianLipConcen

variable {R : ℕ → ℝ → ℝ → Prop} {k : ℕ} {C M L q s W U H : ℝ}

variable {X : Type*} [AddCommGroup X] {n b : ℕ}

def SliceTerms (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (C H U s : ℝ) (f : (Fin b → ℝ) → ℝ) :=
  ∃ (m : ℕ) (e : Fin m → (Fin b → ℝ) → ℝ), (m:ℝ)*C ≤ H/4 ∧
    (∀ i, Integrable (e i) (cloud (Fin b))) ∧
    (∀ i, Lower R k U (∫ z, e i z ∂cloud (Fin b))) ∧ ∀ z, f z ≤ s/H * ∑ i, e i z

lemma first_mean (hc : 1 ≤ C) (hi : Earlier R k C) (hu : 0 < U) (hH : 1 ≤ H)
    (hs : 0 < s) {f : (Fin b → ℝ) → ℝ} (hf : Measurable f) (hn : ∀ z, 0 ≤ f z)
    (ht : SliceTerms R k C H U s f) :
    Integrable f (cloud (Fin b)) ∧ (∫ z, f z ∂cloud (Fin b)) ≤ s*U/4 := by
  obtain ⟨m,e,hcard,he,hp,hb⟩ := ht
  obtain ⟨hint,hmean⟩ := earlier_sum hc hi hu.le e hcard he hp
  have h : Integrable f (cloud (Fin b)) :=
    (hint.const_mul (s/H)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hn z)]; exact hb z)
  refine ⟨h,(integral_mono h (hint.const_mul (s/H)) hb).trans ?_⟩
  rw [integral_const_mul]
  have hp' := zero_lt_one.trans_le hH
  refine (mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ s/H)).trans_eq ?_
  field_simp

def Substitution (R : ℕ → ℝ → ℝ → Prop) (k : ℕ) (C L q U s : ℝ)
    (unit : X → Prop) (V : X → Point n) (a : X → ℝ) :=
  ∃ (b : ℕ) (H Q : ℝ) (P : (Fin b → ℝ) → X) (shift : X → Fin b → ℝ),
    1 ≤ H ∧ Q+2 ≤ (L*q/s)^2 ∧ (∀ x, unit x → energy (shift x) ≤ Q) ∧
    (∀ x, unit x → ∀ z, P (z+shift x) = P z + x) ∧
    (∀ x, Measurable fun z => a (P z - x)) ∧
    (∀ x, Measurable fun z => dist (V x) (V (P z))) ∧
    (∀ z, a (P (-z)) = a (P z)) ∧ SliceTerms R k C H U s (fun z => a (P z)) ∧
    ∀ x, unit x → a x ≤ s*U → expansion q U s H (fun z => dist (V x) (V (P z+x)))

theorem noise_of_substitution (hc : 1 ≤ C) (hi : Earlier R k C)
    (hu : 0 < U) (hq : 0 < q) (hs : 0 < s) (hs' : s ≤ 1)
    {unit : X → Prop} {V : X → Point n} {a : X → ℝ} {hn : 0 < n}
    {ha : ∀ x, 0 ≤ a x} {ht : ∀ x y z, a (x-y) ≤ a (z-x) + a (z-y)}
    {he : Moves unit V a L} (h : Substitution R k C L q U s unit V a) :
    Noise (linearModel unit V a hn ha ht he) q U s := by
  obtain ⟨b,H,Q,P,u,hH,hQ,hE,hT,hm,hd,hsym,hfirst,hsecond⟩ := h
  obtain ⟨hint,hmean⟩ := first_mean hc hi hu hH hs
    (by simpa using hm 0 : Measurable fun z => a (P z)) (fun z => ha _) hfirst
  exact ⟨b,Q,P,u,hQ,hE,hT,hm,hd,hint,hsym,hmean,
    fun x hx hb => second_mean hs hs' hH hq hu (hsecond x hx hb)⟩

end SomeBounds.Decoupling.Contraction
end
