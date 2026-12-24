import SomeBounds.Decoupling.NativeSection

/-!
# A single sequence for all label tuples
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

lemma common_sequence {L T : Type*} [MeasurableSpace T] (μ : L → Measure T)
    (f : ℕ → L → T → ℝ) (h : L → T → ℝ)
    (ht : ∀ l, TendstoInMeasure (μ l) (fun i => f i l) atTop (h l)) (s : Finset L) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ l ∈ s, ∀ᵐ x ∂μ l,
      Tendsto (fun i => f (a i) l x) atTop (𝓝 (h l x)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert l s _ ih =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hs⟩ := ((ht l).comp ha.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨a ∘ b,ha.comp hb,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|hk
    · exact hs
    exact (he k hk).mono fun x hx => hx.comp hb.tendsto_atTop

variable [Fintype D]

theorem sequence (H : Kernels ν g 2) :
    ∃ Q : ℕ → Questions S, ∀ l, ∀ᵐ x ∂Measure.pi (laws ν l),
      Tendsto (fun i => step ν g (Q i) l x) atTop (𝓝 (g l x)) := by
  have hl : ∀ l j, IsProbabilityMeasure (laws ν l j) :=
    fun l j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
  choose A ha using fun m : ℕ => simultaneous H.finite (order_one le_rfl) ENNReal.ofReal_ne_top
    (show (m : ℝ≥0∞)⁻¹ ≠ 0 from ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m))
  have ht (l) : TendstoInMeasure (Measure.pi (laws ν l))
      (fun m => step ν g (A m) l) atTop (g l) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm
      (show ENNReal.ofReal 2 ≠ 0 by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ => bot_le) fun m => ?_
    rw [eLpNorm_sub_comm]
    exact ha m (A m) (Subset.refl _) l
  obtain ⟨a,_,hs⟩ := common_sequence (fun l => Measure.pi (laws ν l))
    (fun m => step ν g (A m)) g ht univ
  exact ⟨A ∘ a, fun l => hs l (mem_univ _)⟩

lemma splice_law (I : Finset D) (l : D → Fin n) (k : I → Fin n) :
    MeasurePreserving (fun z : (D → Fin n → S) × (I → S) =>
      splice I (selectLabels l z.1) z.2) ((rows ν).prod (law ν I k))
      (Measure.pi (laws ν (splice I l k))) := by
  let P := laws ν l
  let R := laws ν (splice I l k)
  have hP : ∀ j, IsProbabilityMeasure (P j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (ν j (l j)))
  have hR : ∀ j, IsProbabilityMeasure (R j) :=
    fun j => inferInstanceAs (IsProbabilityMeasure (ν j (splice I l k j)))
  have ho := (measurePreserving_snd.comp
    (measurePreserving_piEquivPiSubtypeProd P (fun j => j ∈ I))).comp (selection_law ν l)
  have hb := (measurePreserving_piEquivPiSubtypeProd R (fun j => j ∈ I)).symm
  have hi : (fun j : I => R j.val) = distribution ν I k := by
    funext j
    simp [R,laws,distribution,splice,j.property]
  have he : (fun j : {d // d ∉ I} => R j.val) = fun j => P j.val := by
    funext j
    simp [P,R,laws,splice,j.property]
  have ht (a : Fintype I) :
      @Measure.pi I (fun _ => S) a _ (distribution ν I k) = law ν I k := by
    exact congrArg (fun b => @Measure.pi I (fun _ => S) b _ (distribution ν I k))
      (Subsingleton.elim a _)
  rw [hi,he,ht] at hb
  have hprod := (MeasurePreserving.id (law ν I k)).prod ho
  have hs := hprod.comp (Measure.measurePreserving_swap (μ := rows ν) (ν := law ν I k))
  have h := hb.comp hs
  exact h

lemma on_sections_ae {l : D → Fin n} {k : I → Fin n} {p : (D → S) → Prop}
    (h : ∀ᵐ x ∂Measure.pi (laws ν (splice I l k)), p x) :
    ∀ᵐ X ∂rows ν, ∀ᵐ y ∂law ν I k, p (splice I (selectLabels l X) y) :=
  Measure.ae_ae_of_ae_prod ((splice_law I l k).quasiMeasurePreserving.ae h)

end SomeBounds.Decoupling.NativeSections
