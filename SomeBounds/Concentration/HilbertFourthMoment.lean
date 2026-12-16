import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace
namespace HilbertMoments

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

private def cubic (x : H) : H := ‖x‖^2 • x

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
private theorem cubic_integrable {X : Ω → H} (hX : MemLp X 4 P) :
    Integrable (fun ω => cubic (X ω)) P := by
  have h3 : MemLp X (3 : ℕ) P := hX.mono_exponent (by norm_num)
  refine h3.integrable_norm_pow'.mono' ?_ (ae_of_all _ fun ω => ?_)
  · exact (show Continuous (cubic : H → H) by unfold cubic; fun_prop).comp_aestronglyMeasurable hX.aestronglyMeasurable
  · simp only [cubic, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X ω‖)]
    exact le_of_eq (by ring)

omit [SecondCountableTopology H] in
/-- Inserting an independent centered vector adds its variance and costs at
most six times the product of the two second moments in the fourth moment. -/
private theorem add_moments {X Y : Ω → H} (ind : IndepFun X Y P)
    (hX : MemLp X 4 P) (hY : MemLp Y 4 P) (zx : ∫ ω, X ω ∂P = 0) (zy : ∫ ω, Y ω ∂P = 0) :
    (∫ ω, ‖X ω + Y ω‖^2 ∂P) = (∫ ω, ‖X ω‖^2 ∂P) + ∫ ω, ‖Y ω‖^2 ∂P ∧
    (∫ ω, ‖X ω + Y ω‖^4 ∂P) ≤ (∫ ω, ‖X ω‖^4 ∂P) + (∫ ω, ‖Y ω‖^4 ∂P) +
      6*(∫ ω, ‖X ω‖^2 ∂P)*(∫ ω, ‖Y ω‖^2 ∂P) := by
  let A := fun ω => ‖X ω‖^2
  let B := fun ω => ‖Y ω‖^2
  have ix := hX.integrable (by norm_num)
  have iy := hY.integrable (by norm_num)
  have ia : Integrable A P := MemLp.integrable_norm_pow' (hX.mono_exponent (show (2:ℕ) ≤ (4:ENNReal) by norm_num))
  have ib : Integrable B P := MemLp.integrable_norm_pow' (hY.mono_exponent (show (2:ℕ) ≤ (4:ENNReal) by norm_num))
  have mc : Measurable (cubic : H → H) := (show Continuous (cubic : H → H) by unfold cubic; fun_prop).measurable
  have ms : Measurable (fun x : H => ‖x‖^2) := by fun_prop
  have iab : IndepFun A B P := ind.comp ms ms
  have icx := ind.comp mc measurable_id
  have icy := ind.comp measurable_id mc
  let I := fun ω => ⟪X ω,Y ω⟫
  let J := fun ω => ⟪cubic (X ω),Y ω⟫
  let K := fun ω => ⟪X ω,cubic (Y ω)⟫
  have ii : Integrable I P := ind.integrable_bilin ix iy (innerSL ℝ)
  have ij : Integrable J P := icx.integrable_bilin (cubic_integrable hX) iy (innerSL ℝ)
  have ik : Integrable K P := icy.integrable_bilin ix (cubic_integrable hY) (innerSL ℝ)
  have zi : ∫ ω, I ω ∂P = 0 := by
    change (∫ ω, innerSL ℝ (X ω) (Y ω) ∂P) = _
    rw [ind.integral_bilin ix iy, zx]; simp
  have zj : ∫ ω, J ω ∂P = 0 := by
    have e := icx.integral_bilin (cubic_integrable hX) iy (innerSL ℝ)
    change (∫ ω, J ω ∂P) = innerSL ℝ _ (∫ ω, Y ω ∂P) at e
    simpa [zy] using e
  have zk : ∫ ω, K ω ∂P = 0 := by
    have e := icy.integral_bilin ix (cubic_integrable hY) (innerSL ℝ)
    change (∫ ω, K ω ∂P) = innerSL ℝ (∫ ω, X ω ∂P) _ at e
    simpa [zx] using e
  constructor
  · simp_rw [norm_add_sq_real]
    change (∫ ω, (A ω + 2*I ω) + B ω ∂P) = _
    rw [integral_add (f := fun ω => A ω + 2*I ω) (ia.add (ii.const_mul 2)) ib,
      integral_add ia (ii.const_mul 2), integral_const_mul, zi]
    dsimp only [A,B]
    ring
  · have cross : Integrable (fun ω => A ω * B ω) P := iab.integrable_mul ia ib
    have i4 := hX.integrable_norm_pow' (p := 4)
    have j4 := hY.integrable_norm_pow' (p := 4)
    have point (ω : Ω) : ‖X ω + Y ω‖^4 ≤ ‖X ω‖^4 + ‖Y ω‖^4 +
        6*(A ω*B ω) + 4*J ω + 4*K ω := by
      dsimp only [J,K,A,B,cubic]
      rw [real_inner_smul_left, real_inner_smul_right, show ‖X ω + Y ω‖^4 = (‖X ω + Y ω‖^2)^2 by ring,
        norm_add_sq_real]
      have cs := sq_le_sq.mpr ((abs_real_inner_le_norm (X ω) (Y ω)).trans (le_abs_self _))
      nlinarith only [cs]
    have h := integral_mono (hX.add hY).integrable_norm_pow'
      ((((i4.add j4).add (cross.const_mul 6)).add (ij.const_mul 4)).add (ik.const_mul 4)) point
    simp only [Pi.add_apply] at h
    rw [integral_add _ (ik.const_mul 4), integral_add _ (ij.const_mul 4), integral_add _ (cross.const_mul 6),
      integral_add i4 j4, integral_const_mul, integral_const_mul, integral_const_mul,
      iab.integral_fun_mul_eq_mul_integral ia.aestronglyMeasurable ib.aestronglyMeasurable, zj, zk] at h
    · linarith only [h]
    all_goals first | exact i4.add j4 | exact (i4.add j4).add (cross.const_mul 6) |
      exact ((i4.add j4).add (cross.const_mul 6)).add (ij.const_mul 4)

/-- Fourth moment of the mean of independent centered Hilbert-valued vectors.
The row distributions may differ. -/
theorem mean_fourth {n : ℕ} (X : Fin n → Ω → H) (ind : iIndepFun X P)
    (mom : ∀ i, MemLp (X i) 4 P) (center : ∀ i, ∫ ω, X i ω ∂P = 0) :
    (∫ ω, ‖(n:ℝ)⁻¹ • ∑ i, X i ω‖^4 ∂P) ≤
    (∑ i, ∫ ω, ‖X i ω‖^4 ∂P)/(n:ℝ)^4 + 3*((∑ i, ∫ ω, ‖X i ω‖^2 ∂P)/(n:ℝ)^2)^2 := by
  classical
  have sums (s : Finset (Fin n)) :
      (∫ ω, ‖∑ i ∈ s, X i ω‖^2 ∂P) = ∑ i ∈ s, ∫ ω, ‖X i ω‖^2 ∂P ∧
      (∫ ω, ‖∑ i ∈ s, X i ω‖^4 ∂P) ≤ (∑ i ∈ s, ∫ ω, ‖X i ω‖^4 ∂P) +
        3*(∑ i ∈ s, ∫ ω, ‖X i ω‖^2 ∂P)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have indep := ind.indepFun_finsetSum_of_notMem₀ (fun j => (mom j).aemeasurable) hi
      let S := fun ω => ∑ j ∈ s, X j ω
      have ii j := (mom j).integrable (by norm_num)
      have zero : ∫ ω, S ω ∂P = 0 := by simp [S,integral_finsetSum _ (fun j _ => ii j),center]
      have step := add_moments (X := S) (Y := X i) (by convert indep using 1; ext ω; simp [S])
        (memLp_finsetSum _ fun j _ => mom j) (mom i) zero (center i)
      simp only [sum_insert hi]
      simp_rw [add_comm (X i _) _]
      dsimp only [S] at step
      rw [ih.1] at step
      constructor
      · linarith only [step.1]
      · nlinarith only [step.2, ih.2, sq_nonneg (∫ ω, ‖X i ω‖^2 ∂P)]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity),
    mul_pow, integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (sums univ).2 (show 0 ≤ ((n:ℝ)⁻¹)^4 by positivity)
  convert h using 1; ring

end HilbertMoments
