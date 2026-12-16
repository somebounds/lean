import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

/-! One-sided contraction excerpt from auto-res/lean-rademacher, db9f187.
Copyright (c) 2025 AutoRes. See LICENSE-FoML. Adapted for Lean 4.36. -/
namespace RademacherContraction
noncomputable section
universe u v w
open Real
variable {n : ℕ}
def Signs (n : ℕ) : Type := Fin n → ({-1, 1} : Finset ℤ)

instance : Fintype (Signs n) := inferInstanceAs (Fintype (Fin n → { x // x ∈ {-1, 1} }))

variable {ι : Type v} {𝒳 : Type w}
def normalizedRademacherSum
    (n : ℕ) (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳)
    (σ : Signs n) (h : ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * F h (S k)
def empiricalRademacherFunctional
    (n : ℕ) (φ : ℝ → ℝ) (F : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) : ℝ :=
  (Fintype.card (Signs n) : ℝ)⁻¹ *
    ∑ σ : Signs n, ⨆ h, φ (normalizedRademacherSum n F S σ h)

def empiricalRademacherComplexity_without_abs (n : ℕ) (f : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) : ℝ :=
  (Fintype.card (Signs n) : ℝ)⁻¹ *
    ∑ σ : Signs n, ⨆ i, (n : ℝ)⁻¹ * ∑ k : Fin n, (σ k : ℝ) * f i (S k)
@[simp]
theorem empiricalRademacherFunctional_id
    (n : ℕ) (f : ι → 𝒳 → ℝ) (S : Fin n → 𝒳) :
    empiricalRademacherFunctional n id f S =
      empiricalRademacherComplexity_without_abs n f S :=
  rfl
lemma sigma_eq (f : ℤ → (Signs n) → ℝ) :
  ∑ σ' ∈ ({-1,1} : Finset ℤ), ∑ σ : Signs n, f σ' σ
  = ∑ σ : Signs (n + 1), f (σ (Fin.last n)) (Fin.init σ)  := by
  calc
    _ = ∑ σ : ({-1,1} : Finset ℤ) × (Signs n), f σ.1 σ.2 := by
      exact Eq.symm (Fintype.sum_prod_type _)
    _ = ∑ σ : Signs (n + 1), (fun σ' ↦ f σ'.1 σ'.2) ((Fin.snocEquiv (fun _ ↦ ({-1,1} : Finset ℤ))).symm σ) := by
      dsimp only [Signs]
      exact (Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ ({-1,1} : Finset ℤ)).symm _ _ fun _ ↦ rfl).symm
    _ = _ := rfl
lemma abs_sigma (σ : ({-1, 1} : Finset ℤ)) : |@Int.cast ℝ instIntCast σ.1| = 1 := by aesop

section FiniteCase
variable {H : Type u}
private lemma two_iSup_contraction
    [Fintype H] [Nonempty H]
    (A x : H → ℝ) (ψ : ℝ → ℝ) {L : ℝ}
    (hψ : ∀ u v, |ψ u - ψ v| ≤ L * |u - v|) :
    (⨆ h, A h + ψ (x h)) + (⨆ h, A h - ψ (x h)) ≤
      (⨆ h, A h + L * x h) + (⨆ h, A h - L * x h) := by
  obtain ⟨h₁, hh₁⟩ :=
    exists_eq_ciSup_of_finite (f := fun h ↦ A h + ψ (x h))
  obtain ⟨h₂, hh₂⟩ :=
    exists_eq_ciSup_of_finite (f := fun h ↦ A h - ψ (x h))
  rw [← hh₁, ← hh₂]
  by_cases hx : x h₂ ≤ x h₁
  · have hdiff : ψ (x h₁) - ψ (x h₂) ≤ L * (x h₁ - x h₂) := by
      calc
        ψ (x h₁) - ψ (x h₂) ≤ |ψ (x h₁) - ψ (x h₂)| :=
          le_abs_self _
        _ ≤ L * |x h₁ - x h₂| := hψ _ _
        _ = L * (x h₁ - x h₂) := by rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    calc
      (A h₁ + ψ (x h₁)) + (A h₂ - ψ (x h₂)) =
          A h₁ + A h₂ + (ψ (x h₁) - ψ (x h₂)) := by ring
      _ ≤ A h₁ + A h₂ + L * (x h₁ - x h₂) := by linarith
      _ = (A h₁ + L * x h₁) + (A h₂ - L * x h₂) := by ring
      _ ≤ (⨆ h, A h + L * x h) + (⨆ h, A h - L * x h) := by
        exact add_le_add
          (le_ciSup
            (f := fun h ↦ A h + L * x h) (Finite.bddAbove_range _) h₁)
          (le_ciSup
            (f := fun h ↦ A h - L * x h) (Finite.bddAbove_range _) h₂)
  · have hx' : x h₁ ≤ x h₂ := le_of_not_ge hx
    have hdiff : ψ (x h₁) - ψ (x h₂) ≤ L * (x h₂ - x h₁) := by
      calc
        ψ (x h₁) - ψ (x h₂) ≤ |ψ (x h₁) - ψ (x h₂)| :=
          le_abs_self _
        _ ≤ L * |x h₁ - x h₂| := hψ _ _
        _ = L * (x h₂ - x h₁) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx')]
    calc
      (A h₁ + ψ (x h₁)) + (A h₂ - ψ (x h₂)) =
          A h₁ + A h₂ + (ψ (x h₁) - ψ (x h₂)) := by ring
      _ ≤ A h₁ + A h₂ + L * (x h₂ - x h₁) := by linarith
      _ = (A h₂ + L * x h₂) + (A h₁ - L * x h₁) := by ring
      _ ≤ (⨆ h, A h + L * x h) + (⨆ h, A h - L * x h) := by
        exact add_le_add
          (le_ciSup
            (f := fun h ↦ A h + L * x h) (Finite.bddAbove_range _) h₂)
          (le_ciSup
            (f := fun h ↦ A h - L * x h) (Finite.bddAbove_range _) h₁)

/--
The finite-sign, one-sided contraction principle, strengthened by an arbitrary
offset `c`.  The offset is what makes induction over the sample coordinates
possible.
-/
private theorem sum_iSup_contraction_one_sided
    [Fintype H] [Nonempty H]
    (n : ℕ) (a : H → Fin n → ℝ) (ψ : Fin n → ℝ → ℝ)
    (c : H → ℝ) {L : ℝ}
    (hψ : ∀ k u v, |ψ k u - ψ k v| ≤ L * |u - v|) :
    (∑ σ : Signs n,
        ⨆ h, c h + ∑ k : Fin n, (σ k : ℝ) * ψ k (a h k)) ≤
      ∑ σ : Signs n,
        ⨆ h, c h + L * ∑ k : Fin n, (σ k : ℝ) * a h k := by
  induction n generalizing c with
  | zero =>
      simp
  | succ m ih =>
      let a₀ : H → Fin m → ℝ := fun h k ↦ a h k.castSucc
      let ψ₀ : Fin m → ℝ → ℝ := fun k ↦ ψ k.castSucc
      let x : H → ℝ := fun h ↦ a h (Fin.last m)
      have hψ₀ : ∀ k u v, |ψ₀ k u - ψ₀ k v| ≤ L * |u - v| :=
        fun k u v ↦ hψ k.castSucc u v
      have hlast :
          ∑ τ : Signs m,
              ((⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                    ψ (Fin.last m) (x h)) +
                (⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) -
                    ψ (Fin.last m) (x h))) ≤
            ∑ τ : Signs m,
              ((⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                    L * x h) +
                (⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) -
                    L * x h)) := by
        apply Finset.sum_le_sum
        intro τ _
        let A : H → ℝ :=
          fun h ↦ c h + ∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)
        simpa [A, add_assoc] using
          two_iSup_contraction A x (ψ (Fin.last m))
            (hψ (Fin.last m))
      have hminus :=
        ih (a := a₀) (ψ := ψ₀) (c := fun h ↦ c h - L * x h) hψ₀
      have hplus :=
        ih (a := a₀) (ψ := ψ₀) (c := fun h ↦ c h + L * x h) hψ₀
      let q : ℤ → Signs m → ℝ :=
        fun s τ ↦
          ⨆ h,
            c h +
              ((∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                (s : ℝ) * ψ (Fin.last m) (x h))
      let qL : ℤ → Signs m → ℝ :=
        fun s τ ↦
          ⨆ h,
            c h +
              L *
                ((∑ k : Fin m, (τ k : ℝ) * a₀ h k) +
                  (s : ℝ) * x h)
      calc
        (∑ σ : Signs (m + 1),
            ⨆ h, c h + ∑ k : Fin (m + 1),
              (σ k : ℝ) * ψ k (a h k)) =
          ∑ σ : Signs (m + 1), q (σ (Fin.last m)) (Fin.init σ) := by
              apply Finset.sum_congr rfl
              intro σ _
              dsimp only [q]
              apply congrArg
              funext h
              rw [Fin.sum_univ_castSucc]
              rfl
        _ =
          ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ τ : Signs m,
              ⨆ h,
                c h +
                  ((∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                    (s : ℝ) * ψ (Fin.last m) (x h)) := by
              exact (sigma_eq (n := m) q).symm
        _ =
            ∑ τ : Signs m,
              ((⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) -
                    ψ (Fin.last m) (x h)) +
                (⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                    ψ (Fin.last m) (x h))) := by
              simp [Finset.sum_add_distrib, add_comm, add_left_comm]
              apply Finset.sum_congr rfl
              intro τ _
              apply congrArg
              funext h
              ring
        _ ≤ ∑ τ : Signs m,
              ((⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) -
                    L * x h) +
                (⨆ h,
                  c h + (∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
                    L * x h)) := by
              simpa [add_comm] using hlast
        _ = (∑ τ : Signs m,
              ⨆ h,
                (c h - L * x h) +
                  ∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k)) +
            ∑ τ : Signs m,
              ⨆ h,
                (c h + L * x h) +
                  ∑ k : Fin m, (τ k : ℝ) * ψ₀ k (a₀ h k) := by
              simp only [Finset.sum_add_distrib]
              congr 1 <;> apply Finset.sum_congr rfl <;> intro τ _ <;>
                apply congrArg <;> funext h <;> ring
        _ ≤ (∑ τ : Signs m,
              ⨆ h,
                (c h - L * x h) +
                  L * ∑ k : Fin m, (τ k : ℝ) * a₀ h k) +
            ∑ τ : Signs m,
              ⨆ h,
                (c h + L * x h) +
                  L * ∑ k : Fin m, (τ k : ℝ) * a₀ h k :=
              add_le_add hminus hplus
        _ = ∑ s ∈ ({-1, 1} : Finset ℤ), ∑ τ : Signs m,
              ⨆ h,
                c h +
                  L *
                    ((∑ k : Fin m, (τ k : ℝ) * a₀ h k) +
                      (s : ℝ) * x h) := by
              simp [add_comm, add_assoc]
              congr 1 <;> apply Finset.sum_congr rfl <;> intro τ _ <;>
                apply congrArg <;> funext h <;> ring
        _ = ∑ σ : Signs (m + 1), qL (σ (Fin.last m)) (Fin.init σ) :=
              sigma_eq (n := m) qL
        _ = ∑ σ : Signs (m + 1),
              ⨆ h, c h + L * ∑ k : Fin (m + 1),
                (σ k : ℝ) * a h k := by
              apply Finset.sum_congr rfl
              intro σ _
              dsimp only [qL]
              apply congrArg
              funext h
              rw [Fin.sum_univ_castSucc]
              rfl

/--
One-sided empirical Rademacher contraction for a finite hypothesis class.

Unlike the absolute convention, the one-sided convention has constant `L`.
The map may depend on the observation `x`; this is useful for supervised
losses, where the contraction map depends on the observed label.
-/
theorem empiricalRademacherComplexity_without_abs_contraction_finite
    [Fintype H] [Nonempty H]
    (n : ℕ) (F : H → 𝒳 → ℝ) (ψ : 𝒳 → ℝ → ℝ)
    (S : Fin n → 𝒳) {L : ℝ} (hL : 0 ≤ L)
    (hψ : ∀ x u v, |ψ x u - ψ x v| ≤ L * |u - v|) :
    empiricalRademacherComplexity_without_abs n
        (fun h x ↦ ψ x (F h x)) S ≤
      L * empiricalRademacherComplexity_without_abs n F S := by
  let q : ℝ := (n : ℝ)⁻¹
  have hq : 0 ≤ q := by positivity
  have hcontract :=
    sum_iSup_contraction_one_sided n
      (fun h k ↦ F h (S k))
      (fun k u ↦ q * ψ (S k) u)
      (fun _ ↦ 0) (by
        intro k u v
        rw [← mul_sub, abs_mul, abs_of_nonneg hq]
        calc
          q * |ψ (S k) u - ψ (S k) v| ≤
              q * (L * |u - v|) := by
            gcongr
            exact hψ (S k) u v
          _ = (q * L) * |u - v| := by ring)
  dsimp only [empiricalRademacherComplexity_without_abs]
  calc
    (Fintype.card (Signs n) : ℝ)⁻¹ *
        (∑ σ : Signs n,
        ⨆ h, (n : ℝ)⁻¹ *
          ∑ k : Fin n, (σ k : ℝ) * ψ (S k) (F h (S k))) =
      (Fintype.card (Signs n) : ℝ)⁻¹ *
        (∑ σ : Signs n,
          ⨆ h, (0 : ℝ) +
            ∑ k : Fin n, (σ k : ℝ) *
              (q * ψ (S k) (F h (S k)))) := by
        congr 1
        apply Finset.sum_congr rfl
        intro σ _
        apply congrArg
        funext h
        simp only [zero_add, q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ ≤ (Fintype.card (Signs n) : ℝ)⁻¹ *
        (∑ σ : Signs n,
          ⨆ h, (0 : ℝ) + (q * L) *
            ∑ k : Fin n, (σ k : ℝ) * F h (S k)) :=
      mul_le_mul_of_nonneg_left hcontract (by positivity)
    _ = (Fintype.card (Signs n) : ℝ)⁻¹ *
        (L * ∑ σ : Signs n,
          ⨆ h, (n : ℝ)⁻¹ *
            ∑ k : Fin n, (σ k : ℝ) * F h (S k)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      obtain ⟨hmax, hhmax⟩ :=
        exists_eq_ciSup_of_finite
          (f := fun h ↦ (n : ℝ)⁻¹ *
            ∑ k : Fin n, (σ k : ℝ) * F h (S k))
      apply le_antisymm
      · apply ciSup_le
        intro h
        calc
          0 + (q * L) * ∑ k : Fin n, (σ k : ℝ) * F h (S k) =
              L * ((n : ℝ)⁻¹ *
                ∑ k : Fin n, (σ k : ℝ) * F h (S k)) := by
            simp only [zero_add, q]
            ring
          _ ≤ L * (⨆ h, (n : ℝ)⁻¹ *
                ∑ k : Fin n, (σ k : ℝ) * F h (S k)) := by
            gcongr
            exact le_ciSup
              (f := fun h ↦ (n : ℝ)⁻¹ *
                ∑ k : Fin n, (σ k : ℝ) * F h (S k))
              (Finite.bddAbove_range _) h
      · rw [← hhmax]
        calc
          L * ((n : ℝ)⁻¹ *
              ∑ k : Fin n, (σ k : ℝ) * F hmax (S k)) =
              0 + (q * L) *
                ∑ k : Fin n, (σ k : ℝ) * F hmax (S k) := by
            simp only [zero_add, q]
            ring
          _ ≤ ⨆ h, 0 + (q * L) *
              ∑ k : Fin n, (σ k : ℝ) * F h (S k) :=
            le_ciSup
              (f := fun h ↦ 0 + (q * L) *
                ∑ k : Fin n, (σ k : ℝ) * F h (S k))
              (Finite.bddAbove_range _) hmax
    _ = L * ((Fintype.card (Signs n) : ℝ)⁻¹ *
        ∑ σ : Signs n,
          ⨆ h, (n : ℝ)⁻¹ *
            ∑ k : Fin n, (σ k : ℝ) * F h (S k)) := by ring

end FiniteCase
end
variable {H 𝒳 : Type*} {n : ℕ}

/- The sign type is nonempty. -/
instance instNonemptySigns : Nonempty (Signs n) := ⟨fun _ => ⟨1, by simp⟩⟩

theorem abs_normalizedRademacherSum_le (F : H → 𝒳 → ℝ) (S : Fin n → 𝒳) (σ : Signs n) (h : H) :
    |normalizedRademacherSum n F S σ h| ≤ (n : ℝ)⁻¹ * ∑ k, |F h (S k)| := by
  unfold normalizedRademacherSum
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [abs_mul, abs_sigma, one_mul]

theorem abs_normalizedRademacherSum_le_of_bound (F : H → 𝒳 → ℝ) (S : Fin n → 𝒳) {b : ℝ}
    (hb : 0 ≤ b) (hF : ∀ h k, |F h (S k)| ≤ b) (σ : Signs n) (h : H) :
    |normalizedRademacherSum n F S σ h| ≤ b := by
  refine (abs_normalizedRademacherSum_le F S σ h).trans ?_
  calc (n : ℝ)⁻¹ * ∑ k, |F h (S k)| ≤ (n : ℝ)⁻¹ * ∑ _k : Fin n, b := by
        gcongr with k; exact hF h k
    _ = (n : ℝ)⁻¹ * (n * b) := by simp
    _ ≤ b := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn; simpa using hb
        · rw [inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]

/- Bounded ranges of the (post-processed) Rademacher sums from a uniform bound on the class. -/
theorem bddAbove_range_normalizedRademacherSum_of_bound (φ : ℝ → ℝ) (hφ : ∀ u, |φ u| ≤ |u| ∨ φ = id)
    (F : H → 𝒳 → ℝ) (S : Fin n → 𝒳) {b : ℝ} (hb : 0 ≤ b) (hF : ∀ h k, |F h (S k)| ≤ b)
    (σ : Signs n) :
    BddAbove (Set.range fun h => φ (normalizedRademacherSum n F S σ h)) := by
  refine ⟨b, ?_⟩
  rintro _ ⟨h, rfl⟩
  have hs := abs_normalizedRademacherSum_le_of_bound F S hb hF σ h
  rcases hφ (normalizedRademacherSum n F S σ h) with h1 | h1
  · exact (le_abs_self _).trans (h1.trans hs)
  · rw [h1]; exact (le_abs_self _).trans hs

section Approximation

/- Restricting a class to a nonempty finite index set can only decrease the empirical Rademacher
functional (for any post-processing `φ`), provided the ranges are bounded above. -/
theorem empiricalRademacherFunctional_restrict_le (φ : ℝ → ℝ) (F : H → 𝒳 → ℝ) (S : Fin n → 𝒳)
    (T : Finset H) (hT : T.Nonempty)
    (hbdd : ∀ σ : Signs n, BddAbove (Set.range fun h => φ (normalizedRademacherSum n F S σ h))) :
    empiricalRademacherFunctional n φ (fun t : T => F t) S ≤
      empiricalRademacherFunctional n φ F S := by
  have : Nonempty T := hT.to_subtype
  unfold empiricalRademacherFunctional
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  exact ciSup_le fun t => le_ciSup (hbdd σ) (t : H)

theorem exists_finset_empiricalRademacherFunctional_le [Nonempty H] (φ : ℝ → ℝ) (F : H → 𝒳 → ℝ)
    (S : Fin n → 𝒳) {ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ σ : Signs n, BddAbove (Set.range fun h => φ (normalizedRademacherSum n F S σ h))) :
    ∃ T : Finset H, T.Nonempty ∧
      empiricalRademacherFunctional n φ F S ≤
        empiricalRademacherFunctional n φ (fun t : T => F t) S + ε := by
  classical
  have hex : ∀ σ : Signs n, ∃ h : H,
      (⨆ h, φ (normalizedRademacherSum n F S σ h)) - ε < φ (normalizedRademacherSum n F S σ h) :=
    fun σ => exists_lt_of_lt_ciSup (by linarith)
  choose hσ hhσ using hex
  refine ⟨Finset.univ.image hσ, Finset.image_nonempty.mpr Finset.univ_nonempty, ?_⟩
  set T := Finset.univ.image hσ with hTdef
  have : Nonempty T := (Finset.image_nonempty.mpr Finset.univ_nonempty).to_subtype
  have hstep : ∀ σ : Signs n, (⨆ h, φ (normalizedRademacherSum n F S σ h)) ≤
      (⨆ t : T, φ (normalizedRademacherSum n F S σ t)) + ε := by
    intro σ
    have hmem : hσ σ ∈ T := Finset.mem_image_of_mem hσ (Finset.mem_univ σ)
    have hbT : BddAbove (Set.range fun t : T => φ (normalizedRademacherSum n F S σ t)) :=
      (hbdd σ).mono (Set.range_comp_subset_range (Subtype.val : T → H)
        fun h => φ (normalizedRademacherSum n F S σ h))
    have := le_ciSup hbT ⟨hσ σ, hmem⟩
    linarith [hhσ σ]
  unfold empiricalRademacherFunctional
  calc (Fintype.card (Signs n) : ℝ)⁻¹ * ∑ σ, ⨆ h, φ (normalizedRademacherSum n F S σ h)
      ≤ (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ, ((⨆ t : T, φ (normalizedRademacherSum n F S σ t)) + ε) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hstep σ) (by positivity)
    _ = (Fintype.card (Signs n) : ℝ)⁻¹ *
          ∑ σ, (⨆ t : T, φ (normalizedRademacherSum n F S σ t)) + ε := by
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ (by positivity)]
    _ = _ := rfl

end Approximation

section Contraction

theorem empiricalRademacherComplexity_without_abs_contraction [Nonempty H] (n : ℕ)
    (F : H → 𝒳 → ℝ) (ψ : 𝒳 → ℝ → ℝ) (S : Fin n → 𝒳) {L b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hF : ∀ h k, |F h (S k)| ≤ b) (hψ : ∀ x u v, |ψ x u - ψ x v| ≤ L * |u - v|) :
    empiricalRademacherComplexity_without_abs n (fun h x => ψ x (F h x)) S ≤
      L * empiricalRademacherComplexity_without_abs n F S := by
  /- Fix $\varepsilon > 0$ and a finite $T$ with $R(\psi \circ F) \le R(\psi\circ F|_T) +
    \varepsilon$. By the finite contraction $R(\psi \circ F|_T) \le L R(F|_T) \le L R(F)$. -/
  set G : H → 𝒳 → ℝ := fun h x => ψ x (F h x) with hG
  have hGb : ∀ h k, |G h (S k)| ≤ L * b + ⨆ k : Fin n, |ψ (S k) 0| := by
    intro h k
    have h1 : |ψ (S k) (F h (S k))| ≤ |ψ (S k) (F h (S k)) - ψ (S k) 0| + |ψ (S k) 0| := by
      have := abs_sub_abs_le_abs_sub (ψ (S k) (F h (S k))) (ψ (S k) 0)
      linarith
    have h2 : |ψ (S k) (F h (S k)) - ψ (S k) 0| ≤ L * b := by
      refine (hψ _ _ _).trans ?_
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (hF h k) hL
    have h3 : |ψ (S k) 0| ≤ ⨆ k : Fin n, |ψ (S k) 0| :=
      le_ciSup (f := fun k : Fin n => |ψ (S k) 0|) (Set.finite_range _).bddAbove k
    change |ψ (S k) (F h (S k))| ≤ _
    linarith
  have hGb0 : 0 ≤ L * b + ⨆ k : Fin n, |ψ (S k) 0| :=
    add_nonneg (mul_nonneg hL hb) (Real.iSup_nonneg fun _ => abs_nonneg _)
  have hbddG : ∀ σ : Signs n,
      BddAbove (Set.range fun h => id (normalizedRademacherSum n G S σ h)) :=
    bddAbove_range_normalizedRademacherSum_of_bound id (fun _ => Or.inr rfl) G S hGb0 hGb
  have hbddF : ∀ σ : Signs n,
      BddAbove (Set.range fun h => id (normalizedRademacherSum n F S σ h)) :=
    bddAbove_range_normalizedRademacherSum_of_bound id (fun _ => Or.inr rfl) F S hb hF
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨T, hT, hle⟩ := exists_finset_empiricalRademacherFunctional_le id G S hε hbddG
  have : Nonempty T := hT.to_subtype
  have hfin := empiricalRademacherComplexity_without_abs_contraction_finite n (fun t : T => F t)
    ψ S hL hψ
  have hres := empiricalRademacherFunctional_restrict_le id F S T hT hbddF
  simp only [empiricalRademacherFunctional_id] at hle hres
  calc empiricalRademacherComplexity_without_abs n G S
      ≤ empiricalRademacherComplexity_without_abs n (fun t : T => G t) S + ε := hle
    _ ≤ L * empiricalRademacherComplexity_without_abs n (fun t : T => F t) S + ε := by
        gcongr
    _ ≤ L * empiricalRademacherComplexity_without_abs n F S + ε := by
        gcongr
end Contraction
end RademacherContraction
