import SomeBounds.Decoupling.NativeNorm

/-!
# Sections of the actual kernel at fixed outside observations
-/
noncomputable section
open Finset MeasureTheory Real
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.NativeSections
open BanachMoments ExplicitRows FiniteCells BlockTests HigherTails

variable {D S : Type*} [MeasurableSpace S] {I : Finset D} {n : ℕ}

variable {ν : D → Fin n → Measure S} [∀ j k, IsProbabilityMeasure (ν j k)]
    {g : (D → Fin n) → (D → S) → ℝ}
open SectionMaximum ScalarSections
open Filter
open scoped Topology

def splice (I : Finset D) {T : Type*} (l : D → T) (k : I → T) (j : D) :=
  if h : j ∈ I then k ⟨j,h⟩ else l j

/-- The label and observation in I are integrated out. Outside I the
label l selects a fixed entry from each row of the random array X. -/
def kernelSection (g : (D → Fin n) → (D → S) → ℝ)
    (I : Finset D) (l : D → Fin n) (X : D → Fin n → S) : Test I n S :=
  fun k y => g (splice I l k) (splice I (selectLabels l X) y)

variable [Fintype D]

def maximal [NeZero n] (ν : D → Fin n → Measure S)
    (g : (D → Fin n) → (D → S) → ℝ) (i : Index D) (X : D → Fin n → S) :=
  univ.sup' univ_nonempty fun l : D → Fin n => normJ ν i.2 (kernelSection g i.1 l X)

def step (ν : D → Fin n → Measure S) (g : (D → Fin n) → (D → S) → ℝ)
    (Q : Questions S) (l : D → Fin n) :=
  read (ask D Q) (FiniteCells.average (laws ν l) (ask D Q) (g l))

def answer (Q : Questions S) := ask Unit Q ()

lemma grid (H : Kernels ν g 2) (Q : Questions S) :
    Grid ν (answer Q) (weights (H.input le_rfl Q)) :=
  ⟨ask_cells Unit Q (),fun _ _ _ => rfl⟩

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma step_eq (Q : Questions S) (l : D → Fin n) (x : D → S) :
    step ν g Q l x = table ν (questions D Q) g (fun j => (l j,answer Q (x j))) := rfl

omit [∀ j k, IsProbabilityMeasure (ν j k)] in
lemma section_step (Q : Questions S) (l : D → Fin n) (X : D → Fin n → S) :
    kernelSection (step ν g Q) I l X = lift (answer Q)
      (fun y => table ν (questions D Q) g (BlockTests.join I
        (fun j => pick l (encode (questions D Q) X) j,y))) := by
  funext k y
  rw [kernelSection,step_eq,lift]
  apply congrArg (table ν (questions D Q) g)
  funext j
  by_cases hj : j ∈ I <;> simp [BlockTests.join,splice,hj] <;> rfl

lemma step_max [NeZero n] (H : Kernels ν g 2) (Q : Questions S)
    (i : Index D) (X : D → Fin n → S) :
    maximal ν (step ν g Q) i X = maximum (H.input le_rfl Q) i X := by
  simp only [maximal,section_step,(grid H Q).norm_eq,maximum,sliceNorm]

lemma table_bound (Q : Questions S) {M : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M)
    (z : D → Fin n × Answers Q) : ‖table ν (questions D Q) g z‖ ≤ M := by
  have hl : ∀ j, IsProbabilityMeasure (laws ν (Prod.fst ∘ z) j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (ν j (z j).1))
  exact cell_bound _ _ _ _ hm (hv _)

lemma step_bound (Q : Questions S) {M : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M)
    (l : D → Fin n) (x : D → S) : ‖step ν g Q l x‖ ≤ M := by
  rw [step_eq]
  exact table_bound Q hm hv _

lemma max_bound [NeZero n] (H : Kernels ν g 2) (Q : Questions S)
    {M : ℝ} (hm : 0 ≤ M) (hv : Uniform ν g M) (i : Index D) (X : D → Fin n → S) :
    maximum (H.input le_rfl Q) i X ≤ √((n : ℝ)^i.1.card * M^2) := by
  exact sup'_le _ _ fun _ _ => (operator_le _ i.2 _).trans
    (Real.sqrt_le_sqrt (section_envelope _ _ _ fun _ => table_bound Q hm hv _))

lemma max_meas [NeZero n] (H : Kernels ν g 2) (Q : Questions S) (i : Index D) :
    Measurable (maximum (H.input le_rfl Q) i) := by
  let T := H.input le_rfl Q
  exact read_measurable (row_cells T.cells) (fun Y =>
    univ.sup' univ_nonempty fun l : D → Fin n =>
      sliceNorm (weights T) i.2 (table ν (questions D Q) g) (fun j => pick l Y j))

end SomeBounds.Decoupling.NativeSections
