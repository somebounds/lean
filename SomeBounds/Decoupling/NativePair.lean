import SomeBounds.Decoupling.NativeProjection

/-!
# Pairing a step kernel against arbitrary square-integrable block tests
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {C : Type*} [Fintype C] {ν : D → Fin n → Measure S}
    [∀ j k, IsProbabilityMeasure (ν j k)] {q : S → C} {P : Marginals D (Fin n) C}

def evaluate (ν : D → Fin n → Measure S) (J : Finpartition I) (h : Test I n S)
    (f : ∀ b : J.parts, Test b.val n S) :=
  ∑ l, ∫ x, h l x * productTest J f l x ∂law ν I l

lemma Grid.cell_test (hp : Grid ν q P) (f : Test I n S) (l : I → Fin n) (z : I → C) :
    (∫ x in cell (codeMap q I) z, f l x ∂law ν I l) =
      BlockTests.weight P I (indices l z) * project ν q f (indices l z) := by
  rw [hp.cell_weight]
  exact (weighted (distribution ν I l) (codeMap q I) (f l) z).symm

lemma Grid.cell_product (hp : Grid ν q P) (J : Finpartition I)
    (f : ∀ b : J.parts, Test b.val n S) (l : I → Fin n) (z : I → C) :
    (∫ x in cell (codeMap q I) z, productTest J f l x ∂law ν I l) =
      BlockTests.weight P I (indices l z) *
        tensor J (fun b => project ν q (f b)) (indices l z) := by
  have h : (∫ x in cell (codeMap q I) z, productTest J f l x ∂law ν I l) =
      ∏ b : J.parts, ∫ y in cell (codeMap q b.val) (cut J z b),
        f b (cut J l b) y ∂law ν b.val (cut J l b) := by
    simp only [law, rectangle, Measure.restrict_pi_pi]
    exact factor_integral J
      (fun d : I => (ν d (l d)).restrict (q ⁻¹' {z d})) (fun b => f b (cut J l b))
  rw [h,weight_blocks P J, tensor, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ => hp.cell_test (f b) (cut J l b) (cut J z b)

lemma Grid.pair_step (hp : Grid ν q P) (J : Finpartition I) (v : Choices I (Fin n) C → ℝ)
    {f : ∀ b : J.parts, Test b.val n S} (hf : ∀ b, UnitBall ν b.val (f b)) :
    evaluate ν J (lift q v) f =
      BlockTests.pairing P J v (fun b => project ν q (f b)) := by
  rw [evaluate, BlockTests.pairing, label_sum]
  refine sum_congr rfl fun l _ => ?_
  have hc : partitioned (codeMap q I) := fun _ => hp.cells
  have hi : Integrable (fun x => lift q v l x * productTest J f l x) (law ν I l) :=
    (hp.lift_lp v l).integrable_mul ((product_unit ν J hf).lp l)
  rw [integral_by_cells hc (fun _ => hi.integrableOn)]
  refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun z _ => ?_
  have he : Set.EqOn (fun x => lift q v l x * productTest J f l x)
      (fun x => v (indices l z) * productTest J f l x) (cell (codeMap q I) z) := by
    intro x hx
    change code (codeMap q I) x = z at hx
    simp only [lift,hx]
  rw [setIntegral_congr_fun (cell_meas hc z) he, integral_const_mul, hp.cell_product]
  ring

lemma Grid.pair_lift (hp : Grid ν q P) (J : Finpartition I) (v : Choices I (Fin n) C → ℝ)
    (f : ∀ b : J.parts, Choices b.val (Fin n) C → ℝ) :
    evaluate ν J (lift q v) (fun b => lift q (f b)) = BlockTests.pairing P J v f := by
  rw [evaluate, BlockTests.pairing, label_sum]
  refine sum_congr rfl fun l _ => ?_
  let w (z : I → C) := v (indices l z) * tensor J f (indices l z)
  have hc : partitioned (codeMap q I) := fun _ => hp.cells
  refine (read_integral (distribution ν I l) hc w).trans ?_
  refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun z _ => ?_
  rw [hp.cell_weight, cell_mass, mul_assoc]

end SomeBounds.Decoupling.NativeSections
