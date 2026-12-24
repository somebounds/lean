import SomeBounds.Decoupling.BanachExpansion

/-!
# The scalar multilinear operator norms

A coordinate consists of a label and an observation. The measure in
that coordinate sums over labels and averages over observations. Each
block of a partition has its own test with weighted L² norm at most one.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests

open BanachMoments
variable {D L S : Type*} [Fintype S] {I : Finset D}
variable (P : Marginals D L S) (J : Finpartition I)

abbrev Choices (B : Finset D) (L S : Type*) := B → L × S

def weight (B : Finset D) (x : Choices B L S) : ℝ :=
  ∏ d : B, P.mass d (x d).1 (x d).2

lemma weight_nn (B : Finset D) (x : Choices B L S) :
    0 ≤ weight P B x := prod_nonneg fun d _ => P.pos d _ _

/-- The observations on distinct blocks form a product. -/
def blocks : Choices I L S ≃ ((B : J.parts) → Choices B.1 L S) :=
  (J.equivSigmaParts.arrowCongr (Equiv.refl (L × S))).trans
    (Equiv.piCurry (fun (B : J.parts) (_ : B.val) => L × S))

omit [Fintype S] in
lemma blocks_apply (x : Choices I L S) (B : J.parts) (d : B.val) :
    blocks J x B d = x ⟨d,J.le B.property d.property⟩ := rfl

lemma weight_blocks (x : Choices I L S) :
    weight P I x = ∏ B : J.parts, weight P B.1 (blocks J x B) := by
  unfold weight
  rw [← Fintype.prod_sigma']
  exact (Equiv.prod_comp J.equivSigmaParts.symm
    (fun d : I => P.mass d (x d).1 (x d).2)).symm

variable [Fintype L]

/-- Distribute the integral over a product of block functions. -/
lemma factor (f : ∀ B : J.parts, Choices B.val L S → ℝ) :
    (∑ x : Choices I L S, weight P I x * ∏ B, f B (blocks J x B)) =
      ∏ B, ∑ y, weight P B.1 y * f B y := by
  simp_rw [weight_blocks P J,← prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact (blocks J).sum_comp (fun u => ∏ B, weight P B.1 (u B) * f B (u B))

def unit : Set (∀ B : J.parts, Choices B.val L S → ℝ) :=
  {f | ∀ B, ∑ x, weight P B.val x * f B x ^ 2 ≤ 1}

lemma unit_nonempty : (unit P J).Nonempty :=
  ⟨fun _ _ => 0,fun _ => by simp⟩

def tensor (f : ∀ B : J.parts, Choices B.val L S → ℝ) (x : Choices I L S) :=
  ∏ B, f B (blocks J x B)

lemma tensor_unit {f : ∀ B : J.parts, Choices B.val L S → ℝ} (hf : f ∈ unit P J) :
    ∑ x, weight P I x * tensor J f x ^ 2 ≤ 1 := by
  simp only [tensor,← prod_pow]
  rw [factor P J (fun B y => f B y ^ 2)]
  exact prod_le_one₀ (fun B _ => sum_nonneg fun x _ =>
    mul_nonneg (weight_nn P B.val x) (sq_nonneg _)) (fun B _ => hf B)

def energy (I : Finset D) (h : Choices I L S → ℝ) :=
  ∑ x, weight P I x * h x ^ 2

lemma energy_nn (h : Choices I L S → ℝ) :
    0 ≤ energy P I h := sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _ _) (sq_nonneg _)

def pairing (h : Choices I L S → ℝ) (f : ∀ B : J.parts, Choices B.val L S → ℝ) :=
  ∑ x, weight P I x * h x * tensor J f x

lemma pairing_le (h : Choices I L S → ℝ)
    {f : ∀ B : J.parts, Choices B.val L S → ℝ} (hf : f ∈ unit P J) :
    |pairing P J h f| ≤ √(energy P I h) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (f := fun x => weight P I x * h x ^ 2) (g := fun x => weight P I x * tensor J f x ^ 2)
    (fun _ _ => mul_nonneg (weight_nn _ _ _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (weight_nn _ _ _) (sq_nonneg _))
    (fun _ _ => le_of_eq (by ring))) ?_
  exact mul_le_of_le_one_right (energy_nn P h) (tensor_unit P J hf)

def operatorNorm (h : Choices I L S → ℝ) :=
  ⨆ f : unit P J, |pairing P J h f.val|

lemma operator_nonneg (h : Choices I L S → ℝ) :
    0 ≤ operatorNorm P J h := Real.iSup_nonneg fun _ => abs_nonneg _

lemma operator_le (h : Choices I L S → ℝ) :
    operatorNorm P J h ≤ √(energy P I h) := by
  let := (unit_nonempty P J).to_subtype
  exact ciSup_le fun f => pairing_le P J h f.property

lemma test_le (h : Choices I L S → ℝ) {f : ∀ B : J.parts, Choices B.val L S → ℝ}
    (hf : f ∈ unit P J) : |pairing P J h f| ≤ operatorNorm P J h := by
  exact le_ciSup (f := fun u : unit P J => |pairing P J h u.val|)
    ⟨√(energy P I h),by rintro _ ⟨u,rfl⟩; exact pairing_le P J h u.property⟩ ⟨f,hf⟩

end SomeBounds.Decoupling.BlockTests
end

/-!
# The empty partition and the partition with a single block

The empty partition gives the absolute value of the given entry.
One block gives the weighted L² norm, even if some masses vanish.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests
open BanachMoments

variable {D L S : Type*} [Fintype S] [Fintype L] {I : Finset D}
variable (P : Marginals D L S)

theorem empty_norm (J : Finpartition (∅ : Finset D)) (h : Choices (∅ : Finset D) L S → ℝ)
    (x : Choices (∅ : Finset D) L S) : operatorNorm P J h = |h x| := by
  have he : J.parts = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨d,hd⟩ := J.nonempty_of_mem_parts hB
    exact notMem_empty d (J.le hB hd)
  let : IsEmpty J.parts := ⟨fun B => notMem_empty B.val (he ▸ B.property : B.val ∈ (∅ : Finset (Finset D)))⟩
  have hpair (f : ∀ B : J.parts, Choices B.val L S → ℝ) : pairing P J h f = h x := by
    unfold pairing
    rw [Fintype.sum_subsingleton _ x]
    simp [weight,tensor]
  let := (unit_nonempty P J).to_subtype
  simp [operatorNorm,hpair]

/-- On a single block every admissible test is a tensor. -/
lemma single_tensor (J : Finpartition I) (hJ : J.parts = {I}) (g : Choices I L S → ℝ)
    (hg : energy P I g ≤ 1) :
    ∃ f ∈ unit P J, tensor J f = g := by
  let b : J.parts := ⟨I,by simp [hJ]⟩
  have unique (B : J.parts) : B = b := by
    apply Subtype.ext
    exact mem_singleton.mp (hJ ▸ B.property : B.val ∈ ({I} : Finset (Finset D)))
  let : Subsingleton J.parts := ⟨fun B C => (unique B).trans (unique C).symm⟩
  let G (t : Finset D) : Choices t L S → ℝ := if e : I = t then e ▸ g else fun _ => 0
  have hG : G I = g := by simp [G]
  refine ⟨fun B => G B.val,?_,?_⟩
  · intro B
    rw [unique B]
    change energy P I (G I) ≤ 1
    rwa [hG]
  · funext x
    unfold tensor
    rw [Fintype.prod_subsingleton _ b]
    change G I x = g x
    rw [hG]

theorem single_norm (J : Finpartition I) (hJ : J.parts = {I}) (h : Choices I L S → ℝ) :
    operatorNorm P J h = √(energy P I h) := by
  apply (operator_le P J h).antisymm
  rcases (energy_nn P h).eq_or_lt with hz | hp
  · rw [← hz,Real.sqrt_zero]
    exact operator_nonneg P J h
  let r := √(energy P I h)
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr₂ : r^2 = energy P I h := Real.sq_sqrt hp.le
  have hg : energy P I (fun x => h x / r) ≤ 1 := by
    unfold energy
    simp only [div_pow,← mul_div_assoc,← sum_div]
    exact (show energy P I h / r^2 = 1 by rw [hr₂,div_self hp.ne']).le
  obtain ⟨f,hf,he⟩ := single_tensor P J hJ _ hg
  have heq : pairing P J h f = r := by
    unfold pairing
    rw [he]
    simp only [← mul_div_assoc,mul_assoc,← sq,← sum_div]
    change energy P I h / r = r
    rw [← hr₂,sq,mul_div_cancel_right₀ _ hr.ne']
  have bound := test_le P J h hf
  rwa [heq,abs_of_pos hr] at bound

end SomeBounds.Decoupling.BlockTests
end

/-!
# Section norms for the scalar partition bound

Fix the labels and observations outside I. Average the square of the
resulting operator norm over the remaining choices. It is bounded by
the squared Hilbert–Schmidt norm of the full array, independently of I.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace SomeBounds.Decoupling.BlockTests
open BanachMoments

variable {D L S : Type*} {I : Finset D}

abbrev Outside (I : Finset D) (L S : Type*) := {d // d ∉ I} → L × S

def join (I : Finset D) : Outside I L S × Choices I L S ≃ (D → L × S) where
  toFun z d := if hd : d ∈ I then z.2 ⟨d,hd⟩ else z.1 ⟨d,hd⟩
  invFun z := (fun d => z d,fun d => z d)
  left_inv z := by
    apply Prod.ext
    · funext d
      simp [d.property]
    · funext d
      simp [d.property]
  right_inv z := by funext d; simp

lemma inner (x : Outside I L S) (y : Choices I L S) (d : I) :
    join I (x,y) d = y d := by simp [join,d.property]

lemma outer (x : Outside I L S) (y : Choices I L S) (d : {d // d ∉ I}) :
    join I (x,y) d = x d := by simp [join,d.property]

variable [Fintype D] [Fintype S] (P : Marginals D L S) (J : Finpartition I)
variable (h : ArraySpace D L S ℝ)

def outerWeight (I : Finset D) (x : Outside I L S) :=
  ∏ d : {d // d ∉ I}, P.mass d (x d).1 (x d).2

lemma outer_nn (x : Outside I L S) : 0 ≤ outerWeight P I x :=
  prod_nonneg fun d _ => P.pos d _ _

def fullWeight (z : D → L × S) := ∏ d, P.mass d (z d).1 (z d).2

lemma weight_join (x : Outside I L S) (y : Choices I L S) :
    fullWeight P (join I (x,y)) = outerWeight P I x * weight P I y := by
  unfold fullWeight outerWeight weight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun d => d ∈ I),mul_comm]
  simp only [inner,outer]
  apply congrArg₂ (· * ·)
  all_goals
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

variable [Fintype L]

def total := ∑ z, fullWeight P z * h z ^ 2

lemma split_total (I : Finset D) :
    total P h = ∑ x : Outside I L S, outerWeight P I x *
      energy P I (fun y => h (join I (x,y))) := by
  unfold total
  rw [← (join I).sum_comp (fun z => fullWeight P z * h z ^ 2),Fintype.sum_prod_type]
  simp only [weight_join,energy,mul_sum,mul_assoc]

omit [Fintype D] in
def sliceNorm (x : Outside I L S) := operatorNorm P J (fun y => h (join I (x,y)))

omit [Fintype D] in
lemma slice_nn (x : Outside I L S) : 0 ≤ sliceNorm P J h x := operator_nonneg P J _

lemma slice_energy :
    (∑ x : Outside I L S, outerWeight P I x * sliceNorm P J h x ^ 2) ≤ total P h := by
  rw [split_total P h I]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (outer_nn P x)
  exact (pow_le_pow_left₀ (slice_nn P J h x) (operator_le P J _) 2).trans_eq
    (Real.sq_sqrt (energy_nn P _))

/-- Outside observations of zero probability do not enter the maximum. -/
def coefficient :=
  ⨆ x : {x : Outside I L S // 0 < outerWeight P I x}, sliceNorm P J h x.val

lemma coeff_nn : 0 ≤ coefficient P J h := Real.iSup_nonneg fun _ => slice_nn _ _ _ _

lemma slice_le (x : Outside I L S) (hx : 0 < outerWeight P I x) :
    sliceNorm P J h x ≤ coefficient P J h := by
  exact le_ciSup (f := fun z : {x : Outside I L S // 0 < outerWeight P I x} =>
    sliceNorm P J h z.val) (Set.finite_range _).bddAbove ⟨x,hx⟩

end SomeBounds.Decoupling.BlockTests
end
