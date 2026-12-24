import SomeBounds.Decoupling.NativeBlocks

/-!
# Passing between cell tests and ordinary tests

The L² norm is unchanged by lifting discrete tests and decreases upon
averaging general tests over the cells. Null cells need no division.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {C : Type*} [Fintype C] {ν : D → Fin n → Measure S}
    [∀ j k, IsProbabilityMeasure (ν j k)] {q : S → C}

def indices (l : I → Fin n) (z : I → C) : Choices I (Fin n) C := fun j => (l j,z j)

def codeMap (q : S → C) (I : Finset D) := fun _ : I => q

def lift (q : S → C) (v : Choices I (Fin n) C → ℝ) : Test I n S :=
  fun l x => v (indices l (code (codeMap q I) x))

def project (ν : D → Fin n → Measure S) (q : S → C) (f : Test I n S)
    (y : Choices I (Fin n) C) :=
  average (distribution ν I (fun j => (y j).1)) (codeMap q I) (f (fun j => (y j).1))
    (fun j => (y j).2)

structure Grid (ν : D → Fin n → Measure S) (q : S → C)
    (P : Marginals D (Fin n) C) : Prop where
  cells : ∀ c, MeasurableSet (q ⁻¹' {c})
  mass_eq : ∀ j l c, P.mass j l c = (ν j l).real (q ⁻¹' {c})

variable {P : Marginals D (Fin n) C}

lemma label_sum (v : Choices I (Fin n) C → ℝ) :
    (∑ y, v y) = ∑ l : I → Fin n, ∑ z : I → C, v (indices l z) := by
  let e := Equiv.arrowProdEquivProdArrow I (fun _ => Fin n) (fun _ => C)
  rw [← e.symm.sum_comp v,Fintype.sum_prod_type]
  rfl

lemma Grid.cell_weight (h : Grid ν q P) (l : I → Fin n) (z : I → C) :
    BlockTests.weight P I (indices l z) = (law ν I l).real (cell (codeMap q I) z) := by
  rw [cell_mass]
  simp only [BlockTests.weight,indices,h.mass_eq,mass,distribution,codeMap]

lemma compare_sums {T : Type*} {a b : Fintype T} {f g : T → ℝ} (h : ∀ t, f t ≤ g t) :
    (∑ t ∈ @Finset.univ T a, f t) ≤ ∑ t ∈ @Finset.univ T b, g t := by
  rw [Subsingleton.elim a b]
  exact sum_le_sum fun t _ => h t

lemma Grid.square (h : Grid ν q P) (v : Choices I (Fin n) C → ℝ) :
    ∑ l, ∫ x, lift q v l x ^ 2 ∂law ν I l = energy P I v := by
  rw [energy,label_sum]
  refine sum_congr rfl fun l _ => ?_
  have hc : partitioned (codeMap q I) := fun _ => h.cells
  refine (lift_square (distribution ν I l) hc (fun z => v (indices l z))).trans ?_
  refine sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun z _ => ?_
  rw [h.cell_weight,cell_mass]

lemma Grid.lift_lp (h : Grid ν q P) (v : Choices I (Fin n) C → ℝ) (l : I → Fin n) :
    MemLp (lift q v l) 2 (law ν I l) := by
  have hc : partitioned (codeMap q I) := fun _ => h.cells
  have hi := read_integrable (distribution ν I l) hc (fun z => v (indices l z))
  exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (read_integrable (distribution ν I l) hc (fun z => v (indices l z)^2))

lemma Grid.lift_unit (h : Grid ν q P) (v : Choices I (Fin n) C → ℝ)
    (hv : energy P I v ≤ 1) : UnitBall ν I (lift q v) :=
  ⟨h.lift_lp v,(h.square v).trans_le hv⟩

omit [Fintype C] in
lemma average_square {A : Type*} [Fintype A] (P : A → Measure S)
    [∀ j, IsProbabilityMeasure (P j)] (q : A → S → C)
    {f : (A → S) → ℝ} (hf : MemLp f 2 (Measure.pi P)) (z : A → C) :
    (Measure.pi P).real (cell q z) * average P q f z ^ 2 ≤
      ∫ x in cell q z, f x ^ 2 ∂Measure.pi P := by
  let c := average P q f z
  have hw : (Measure.pi P).real (cell q z) * c =
      ∫ x in cell q z, f x ∂Measure.pi P := weighted P q f z
  have hi := (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn (s := cell q z)
  have hm := integral_mono ((hi.const_mul (2*c)).sub (integrable_const (c^2)))
    (hf.integrable_sq.integrableOn (s := cell q z))
    (show (fun x => 2*c * f x - c^2) ≤ fun x => f x ^ 2 from
      fun x => by dsimp; nlinarith [sq_nonneg (f x - c)])
  simp only [Pi.sub_apply] at hm
  rw [integral_sub (hi.const_mul (2*c)) (integrable_const (c^2)), integral_const_mul,
    ← hw, setIntegral_const, smul_eq_mul] at hm
  change _ * c ^ 2 ≤ _
  linarith

lemma Grid.project_unit (h : Grid ν q P) {f : Test I n S} (hf : UnitBall ν I f) :
    energy P I (project ν q f) ≤ 1 := by
  rw [energy,label_sum]
  refine le_trans (sum_le_sum fun l _ => ?_) hf.bound
  have hc : partitioned (codeMap q I) := fun _ => h.cells
  rw [integral_by_cells hc (fun _ => (hf.lp l).integrable_sq.integrableOn)]
  refine compare_sums fun z => ?_
  rw [h.cell_weight]
  exact average_square (distribution ν I l) _ (hf.lp l) z

end SomeBounds.Decoupling.NativeSections
