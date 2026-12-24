import SomeBounds.Discrepancy.DonskerPopulation
import SomeBounds.Discrepancy.DonskerMultiplier

/-!
# The tail of the empirical γ₂ functional in outer mean

The conditional lemmas keep `GaussianMultiplierRule` explicit for arbitrary sample
spaces. The companion `_of_canonical` and `_of_pointwise` theorems discharge it
using `DonskerMultiplier` (van der Vaart and Wellner 1996, Corollary 2.9.4 and
Lemma 2.3.11) under the canonical product-coordinate Donsker hypothesis on `Q^ℕ`
or under explicit `DonskerEmpiricalProcess.Pointwise f`.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Real
open scoped Classical ENNReal RealInnerProductSpace
open DonskerEmpiricalProcess (IID Donsker Pointwise)
open MendelsonPartialColoring.Links
open GenericChaining (gaussWidth majorizingConstant majorizingConstant_pos integrable_support
  support_le)
namespace SomeBounds.Discrepancy.DonskerColoring

variable {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {P : Measure Ω} {Q : Measure E} {Z : ℕ → Ω → E} {f : A → E → ℝ} {F : E → ℝ}

/-- Existence of an integrable majorant of mean strictly below ε.
The pointwise bound is required outside a single null set. -/
def OuterMeanLT (P : Measure Ω) (X : Ω → ℝ) (ε : ℝ) :=
  ∃ U : Ω → ℝ, Integrable U P ∧ (∀ᵐ ω ∂P, X ω ≤ U ω) ∧ (∫ ω, U ω ∂P) < ε

def project (Z : ℕ → Ω → E) (F : E → ℝ) (n : ℕ) (ω : Ω) : Vec n :=
  WithLp.toLp 2 (fun i => F (Z i ω) / √n)

def sample (Z : ℕ → Ω → E) (f : A → E → ℝ) (n : ℕ) (ω : Ω) (a : A) : Vec n :=
  project Z (f a) n ω

omit [MeasurableSpace Ω] in
lemma projected_bound (env : Envelope Q f F) (Z : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    ∀ a i, |sample Z f n ω a i| ≤ project Z F n ω i := by
  intro a i
  change |f a (Z i ω) / √n| ≤ F (Z i ω) / √n
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (env.dominates a _) (sqrt_nonneg _)

/-- The Gaussian case of van der Vaart and Wellner (1996), Corollary
2.9.4 and Lemma 2.3.11, applied on the product sample space. The
increment variance of ξ(f-g) is Q[(f-g)²]. No random metric, conditional
width, admissible chain or discrepancy appears in this input. -/
def GaussianMultiplierRule (P : Measure Ω) (Q : Measure E) (Z : ℕ → Ω → E)
    (f : A → E → ℝ) (F : E → ℝ) : Prop :=
  IID P Q Z → Donsker P Q Z f → Envelope Q f F →
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ H : Ω × Vec n → ℝ, Integrable H (P.prod (stdGaussian (Vec n))) ∧
        (∀ᵐ y ∂(P.prod (stdGaussian (Vec n))), ∀ a b, near Q f δ a b →
          |⟪y.2, sample Z f n y.1 a - sample Z f n y.1 b⟫| ≤ H y) ∧
        (∫ y, H y ∂(P.prod (stdGaussian (Vec n)))) < ε

/-- On the canonical product sample space `(ℕ → E, Q^ℕ)`, `GaussianMultiplierRule` holds
with no separability or `Pointwise` assumption on `f`. -/
theorem gaussianMultiplierRule_canonical :
    GaussianMultiplierRule (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f F := by
  intro iid d env ε he
  obtain ⟨δ, hδ, h⟩ :=
    gaussianMultiplier_of_canonical iid d env.measurable env.measurableF env.dominates env.square ε he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn
  exact hn

/-- On an arbitrary `IID P Q Z` sample space, `GaussianMultiplierRule` holds under
explicit `DonskerEmpiricalProcess.Pointwise f`. -/
theorem gaussianMultiplierRule_of_pointwise (pw : Pointwise f) :
    GaussianMultiplierRule P Q Z f F := by
  intro iid d env ε he
  obtain ⟨δ, hδ, h⟩ :=
    gaussianMultiplier_of_pointwise iid d env.measurable env.measurableF env.dominates env.square
      pw ε he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn
  exact hn

/-- Integrating the joint majorant first over the multipliers gives an
outer-mean bound on the random Gaussian width. -/
theorem mean_width [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gaussWidth (localRows (sample Z f n ω) (near Q f δ))) ε := by
  let : IsProbabilityMeasure P := iid.probability
  obtain ⟨δ,hδ,h⟩ := mult iid d env ε he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨H,hi,hm,hE⟩ := hn
  rw [integral_prod _ hi] at hE
  refine ⟨_,hi.integral_prod_left,?_,hE⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hm,(integrable_prod_iff hi.aestronglyMeasurable).mp hi |>.1]
    with ω hw hiw
  let T := localRows (sample Z f n ω) (near Q f δ)
  let a := Classical.arbitrary A
  have hne : T.Nonempty := ⟨_,a,a,near_self _ _ _ _,rfl⟩
  have hb : Bornology.IsBounded T := local_bounded (bounded_image (projected_bound env Z n ω)) _
  apply integral_mono_ae (integrable_support hne hb) hiw
  filter_upwards [hw] with g hg
  apply support_le hne
  rintro _ ⟨i,j,hij,rfl⟩
  exact (le_abs_self _).trans (hg i j hij)

theorem mean_tail [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (mult : GaussianMultiplierRule P Q Z f F) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gamma (sample Z f n ω) s) ε := by
  let : IsProbabilityMeasure Q := iid.obsProbability
  intro ε he
  let L := √2 * majorizingConstant
  have hL : 0 < L := mul_pos (by positivity) majorizingConstant_pos
  obtain ⟨δ,hδ,hw⟩ := mean_width iid d env mult (div_pos he hL)
  obtain ⟨J,hJ⟩ := population_cover d env hδ
  filter_upwards [eventually_ge_atTop (J.card+1)] with s hs
  cases s with
  | zero => omega
  | succ s =>
    have hc : J.card ≤ cap s := by
      have h : s < 2^s := Nat.lt_two_pow_self
      have h' : 2^s < 2^(2^s) := Nat.lt_two_pow_self
      unfold cap
      omega
    filter_upwards [hw] with n hn
    obtain ⟨U,hi,hu,hE⟩ := hn
    refine ⟨_,hi.const_mul L,?_,?_⟩
    · filter_upwards [hu] with ω hω
      exact (tail_of_cover (bounded_image (projected_bound env Z n ω)) _
        (near_self Q f δ) J hJ hc).trans (mul_le_mul_of_nonneg_left hω hL.le)
    · rw [integral_const_mul]
      exact (lt_div_iff₀' hL).mp hE

/-- Helper packaging the pulled-back canonical multiplier bound as `GaussianMultiplierRule`
for a fixed canonical `Donsker` witness. -/
theorem gaussianMultiplierRule_of_canonical_witness (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ H : Ω × Vec n → ℝ, Integrable H (P.prod (stdGaussian (Vec n))) ∧
        (∀ᵐ y ∂(P.prod (stdGaussian (Vec n))), ∀ a b, near Q f δ a b →
          |⟪y.2, sample Z f n y.1 a - sample Z f n y.1 b⟫| ≤ H y) ∧
        (∫ y, H y ∂(P.prod (stdGaussian (Vec n)))) < ε := by
  intro ε he
  obtain ⟨δ, hδ, h⟩ :=
    gaussianMultiplier_of_canonical iid d env.measurable env.measurableF env.dominates env.square ε he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h] with n hn
  exact hn

/-- Unconditional outer-mean width bound under canonical product-coordinate `Donsker`
on `Q^ℕ`, pulled back to any `IID P Q Z` sample. -/
theorem mean_width_of_canonical [Nonempty A] (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gaussWidth (localRows (sample Z f n ω) (near Q f δ))) ε :=
  mean_width iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env) he

/-- Unconditional outer-mean γ₂ tail bound under canonical product-coordinate `Donsker`
on `Q^ℕ`, pulled back to any `IID P Q Z` sample. -/
theorem mean_tail_of_canonical [Nonempty A] (iid : IID P Q Z)
    (d : Donsker (Measure.infinitePi fun _ : ℕ => Q) Q (fun i x => x i) f)
    (env : Envelope Q f F) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gamma (sample Z f n ω) s) ε :=
  mean_tail iid (donsker_of_canonical iid d) env
    (fun _ _ _ => gaussianMultiplierRule_of_canonical_witness iid d env)

/-- Arbitrary-space outer-mean width bound under explicit `Pointwise f`. -/
theorem mean_width_of_pointwise [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : Pointwise f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gaussWidth (localRows (sample Z f n ω) (near Q f δ))) ε :=
  mean_width iid d env (gaussianMultiplierRule_of_pointwise pw) he

/-- Arbitrary-space outer-mean γ₂ tail bound under explicit `Pointwise f`. -/
theorem mean_tail_of_pointwise [Nonempty A] (iid : IID P Q Z) (d : Donsker P Q Z f)
    (env : Envelope Q f F) (pw : Pointwise f) :
    ∀ ε > (0:ℝ), ∀ᶠ s in atTop, ∀ᶠ n in atTop,
      OuterMeanLT P (fun ω => gamma (sample Z f n ω) s) ε :=
  mean_tail iid d env (gaussianMultiplierRule_of_pointwise pw)

end SomeBounds.Discrepancy.DonskerColoring
