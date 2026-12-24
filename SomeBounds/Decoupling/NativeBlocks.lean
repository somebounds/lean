import SomeBounds.Decoupling.ExpectedResult

/-!
# Independent integration over the blocks of a partition

Split the inside labels and observations in exactly the same way. This
works for arbitrary product laws, including restrictions to null cells.
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

def cut (J : Finpartition I) {T : Type*} (x : I → T) (b : J.parts) (d : b.val) :=
  x ⟨d, J.le b.property d.property⟩

def byParts (J : Finpartition I) (T : Type*) : (I → T) ≃ (∀ b : J.parts, b.val → T) :=
  (J.equivSigmaParts.arrowCongr (Equiv.refl T)).trans
    (Equiv.piCurry (fun (b : J.parts) (_ : b.val) => T))

def gather (J : Finpartition I) (S : Type*) [MeasurableSpace S] :
    (∀ b : J.parts, b.val → S) ≃ᵐ (I → S) where
  toEquiv := (byParts J S).symm
  measurable_toFun := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply (J.equivSigmaParts j).2).comp
      (measurable_pi_apply (J.equivSigmaParts j).1)
  measurable_invFun := by
    apply Measurable.of_eval
    intro b
    exact Measurable.of_eval fun (d : b.val) => measurable_pi_apply (⟨d,J.le b.property d.property⟩ : I)

local instance cut_finite (J : Finpartition I) (P : I → Measure S) [∀ j, IsFiniteMeasure (P j)]
    (b : J.parts) (d : b.val) : IsFiniteMeasure (cut J P b d) :=
  inferInstanceAs (IsFiniteMeasure (P ⟨d,J.le b.property d.property⟩))

lemma gather_law (J : Finpartition I) (P : I → Measure S) [∀ j, IsFiniteMeasure (P j)] :
    MeasurePreserving (gather J S)
      (Measure.pi fun b : J.parts => Measure.pi (cut J P b)) (Measure.pi P) := by
  refine ⟨(gather J S).measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
  have he : gather J S ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun b : J.parts => Set.univ.pi (cut J s b)) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h b d
      have eq : cut J (gather J S y) = y := (byParts J S).apply_symm_apply _
      rw [← congrFun (congrFun eq b) d]
      exact h _
    · intro h j
      obtain ⟨⟨b,d⟩,rfl⟩ := J.equivSigmaParts.symm.surjective j
      have eq : cut J (gather J S y) = y := (byParts J S).apply_symm_apply _
      exact (show cut J (gather J S y) b d ∈ cut J s b d by rw [eq]; exact h b d)
  rw [(gather J S).map_apply, he, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_sigma']
  exact Equiv.prod_comp J.equivSigmaParts.symm (fun j : I => P j (s j))

lemma factor_integral (J : Finpartition I) (P : I → Measure S) [∀ j, IsFiniteMeasure (P j)]
    (f : ∀ b : J.parts, (b.val → S) → ℝ) :
    (∫ x, ∏ b, f b (cut J x b) ∂Measure.pi P) =
      ∏ b, ∫ y, f b y ∂Measure.pi (cut J P b) := by
  rw [← (gather_law J P).integral_comp']
  have he (y) : cut J (gather J S y) = y := (byParts J S).apply_symm_apply _
  simp only [he]
  exact integral_fintype_prod_eq_prod f

lemma factor_int (J : Finpartition I) (P : I → Measure S) [∀ j, IsFiniteMeasure (P j)]
    (f : ∀ b : J.parts, (b.val → S) → ℝ)
    (hf : ∀ b, Integrable (f b) (Measure.pi (cut J P b))) :
    Integrable (fun x => ∏ b, f b (cut J x b)) (Measure.pi P) := by
  rw [← (gather_law J P).integrable_comp_emb (gather J S).measurableEmbedding]
  have he (y) : cut J (gather J S y) = y := (byParts J S).apply_symm_apply _
  simp only [Function.comp_def, he]
  exact Integrable.fintype_prod_dep hf

def distribution (ν : D → Fin n → Measure S) (B : Finset D) (l : B → Fin n) :=
  fun j : B => ν j (l j)

abbrev law (ν : D → Fin n → Measure S) (B : Finset D) (l : B → Fin n) :=
  Measure.pi (distribution ν B l)

variable (ν : D → Fin n → Measure S) [∀ j k, IsProbabilityMeasure (ν j k)]

instance (B : Finset D) (l : B → Fin n) (j : B) :
    IsProbabilityMeasure (distribution ν B l j) :=
  inferInstanceAs (IsProbabilityMeasure (ν j (l j)))

abbrev Test (B : Finset D) (n : ℕ) (S : Type*) := (B → Fin n) → (B → S) → ℝ

/-- For each block take the full L² ball, with counting measure on labels. -/
structure UnitBall (B : Finset D) (f : Test B n S) : Prop where
  lp : ∀ l, MemLp (f l) 2 (law ν B l)
  bound : ∑ l, ∫ x, (f l x)^2 ∂law ν B l ≤ 1

def productTest (J : Finpartition I) (f : ∀ b : J.parts, Test b.val n S) : Test I n S :=
  fun l x => ∏ b, f b (cut J l b) (cut J x b)

theorem product_unit (J : Finpartition I) {f : ∀ b : J.parts, Test b.val n S}
    (hf : ∀ b, UnitBall ν b.val (f b)) : UnitBall ν I (productTest J f) := by
  constructor
  · intro l
    have hi := factor_int J (distribution ν I l) (fun b => f b (cut J l b))
      (fun b => ((hf b).lp _).integrable (by norm_num))
    apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    simp only [← Finset.prod_pow]
    exact factor_int J (distribution ν I l) (fun b x => (f b (cut J l b) x)^2)
      (fun b => ((hf b).lp _).integrable_sq)
  · let w (b : J.parts) (l : b.val → Fin n) := ∫ x, f b l x ^ 2 ∂law ν b.val l
    have eq (l : I → Fin n) :
        (∫ x, productTest J f l x ^ 2 ∂law ν I l) = ∏ b, w b (cut J l b) := by
      simp only [productTest, ← Finset.prod_pow]
      exact factor_integral J (distribution ν I l) (fun b x => (f b (cut J l b) x)^2)
    simp only [eq]
    refine le_trans (le_of_eq ((byParts J (Fin n)).sum_comp
      (fun z => ∏ b, w b (z b)))) ?_
    rw [← Fintype.prod_sum w]
    exact Finset.prod_le_one₀ (fun b _ => sum_nonneg fun l _ =>
      integral_nonneg fun x => sq_nonneg _) (fun b _ => (hf b).bound)

end SomeBounds.Decoupling.NativeSections
