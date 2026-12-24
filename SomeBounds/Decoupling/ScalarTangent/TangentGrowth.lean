import Mathlib

/-! Integrate a strict tail inequality for an arbitrary increasing loss.
The small gap between C and D covers jumps of the loss. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SomeBounds.Decoupling.TangentGrowth
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M L : Ω → ℝ} {C D G δ K : ℝ} {Φ : ℝ → ℝ}

lemma upper_tail (hm : ∀ x, 0 ≤ M x) (hl : ∀ x, 0 ≤ L x)
    (hc : 0 < C) (hd : C < D) (hk : 0 < K) (hδ : 0 ≤ δ)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {x | C*r < M x} ≤
      K * P.real {x | r < L x} + δ * P.real {x | r < M x})
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (D*u) ≤ G * Φ u) (hg : 0 < G)
    (u : ℝ) (hu : 0 < u) :
    P.real {x | u < Φ (M x)/G} ≤
      K * P.real {x | u < Φ (L x)} + δ * P.real {x | u < Φ (M x)} := by
  let A := {s : ℝ | 0 ≤ s ∧ u < Φ s}
  have dp := hc.trans hd
  have enter (x) (hx : u < Φ (M x)/G) : M x / D ∈ A := by
    have hp := div_nonneg (hm x) dp.le
    have eq := growth _ hp
    rw [mul_div_cancel₀ _ dp.ne'] at eq
    refine ⟨hp,lt_of_mul_lt_mul_left ?_ hg.le⟩
    exact (lt_div_iff₀ hg |>.mp hx |>.trans_le eq) |> fun e => by rwa [mul_comm u] at e
  by_cases h : A.Nonempty
  · let r := sInf A
    have lower : 0 ∈ lowerBounds A := fun _ ha => ha.1
    have hr : 0 ≤ r := le_csInf h lower
    have sub : {x | u < Φ (M x)/G} ⊆ {x | C*r < M x} := by
      intro x hx
      have hin := enter x hx
      have pos : 0 < M x / D := lt_of_le_of_ne hin.1 fun e => by
        have ht' := hin.2
        rw [← e,zero] at ht'
        exact hu.not_ge ht'.le
      exact (mul_le_mul_of_nonneg_left (csInf_le ⟨0,lower⟩ hin) hc.le).trans_lt
        ((mul_lt_mul_of_pos_right hd pos).trans_eq (mul_div_cancel₀ _ dp.ne'))
    have up (Y : Ω → ℝ) (hy : ∀ x, 0 ≤ Y x) : {x | r < Y x} ⊆ {x | u < Φ (Y x)} := by
      intro x hx
      obtain ⟨s,hs,hxy⟩ := exists_lt_of_csInf_lt h (show r < Y x from hx)
      exact hs.2.trans_le (mono hs.1 (hy x) hxy.le)
    exact (measureReal_mono sub (measure_ne_top P _)).trans ((ht r hr).trans (add_le_add
      (mul_le_mul_of_nonneg_left (measureReal_mono (up L hl)) hk.le)
      (mul_le_mul_of_nonneg_left (measureReal_mono (up M hm)) hδ)))
  · have e : {x | u < Φ (M x)/G} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h ⟨_, enter x hx⟩
    rw [e,measureReal_empty]
    positivity

lemma comparison_integral {F H : Ω → ℝ} (hf : Integrable F P) (hh : Integrable H P)
    (fnn : ∀ x, 0 ≤ F x) (hnn : ∀ x, 0 ≤ H x) (hg : 0 < G)
    (hk : 0 < K) (hδ : 0 ≤ δ) (tiny : G*δ ≤ 1/2)
    (ht : ∀ u : ℝ, 0 < u → P.real {x | u < F x/G} ≤
      K * P.real {x | u < H x} + δ * P.real {x | u < F x}) :
    (∫ x, F x ∂P) ≤ 2 * K * G * ∫ x, H x ∂P := by
  have tm (Y : Ω → ℝ) : Measurable (fun t : ℝ => P {x | t < Y x}) :=
    Antitone.measurable fun _ _ h => measure_mono fun _ hx => h.trans_lt hx
  have he (Y : Ω → ℝ) (hi : Integrable Y P) (hn : ∀ x, 0 ≤ Y x) :
      ENNReal.ofReal (∫ x, Y x ∂P) = ∫⁻ t in Ioi (0:ℝ), P {x | t < Y x} := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
    exact lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hn) hi.aemeasurable
  have fpos := integral_nonneg (μ := P) fnn
  have hpos := integral_nonneg (μ := P) hnn
  have bound : (∫ x, F x/G ∂P) ≤ K * (∫ x, H x ∂P) + δ * ∫ x, F x ∂P := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hk.le, ENNReal.ofReal_mul hδ,
      he _ (hf.div_const G) (fun x => div_nonneg (fnn x) hg.le),he H hh hnn,he F hf fnn,
      ← lintegral_const_mul _ (tm H),← lintegral_const_mul _ (tm F),
      ← lintegral_add_left (show Measurable (fun t : ℝ => ENNReal.ofReal K * P {x | t < H x})
        from measurable_const.mul (tm H))]
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht'
    have b := ENNReal.ofReal_le_ofReal (ht t ht')
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hk.le, ENNReal.ofReal_mul hδ] at b
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top P _)] using b
  rw [integral_div,div_le_iff₀ hg] at bound
  linarith [mul_le_mul_of_nonneg_right tiny fpos]

end SomeBounds.Decoupling.TangentGrowth
end

/-! First truncate the loss, then remove the truncation. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SomeBounds.Decoupling.TangentGrowth
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {M L : Ω → ℝ} {C D G δ K : ℝ} {Φ : ℝ → ℝ}

def cost (P : Measure Ω) (Φ : ℝ → ℝ) (M : Ω → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (Φ (M x)) ∂P

theorem compare (hm : ∀ x, 0 ≤ M x) (hl : ∀ x, 0 ≤ L x)
    (mm : Measurable M) (ml : Measurable L)
    (hc : 0 < C) (hd : C < D) (hk : 0 < K) (hδ : 0 ≤ δ)
    (ht : ∀ r : ℝ, 0 ≤ r → P.real {x | C*r < M x} ≤
      K * P.real {x | r < L x} + δ * P.real {x | r < M x})
    (mono : MonotoneOn Φ (Ici 0)) (zero : Φ 0 = 0)
    (growth : ∀ u, 0 ≤ u → Φ (D*u) ≤ G * Φ u) (hg : 1 ≤ G) (tiny : G*δ ≤ 1/2) :
    cost P Φ M ≤ ENNReal.ofReal (2*K*G) * cost P Φ L := by
  have gp : 0 < G := zero_lt_one.trans_le hg
  let ψ (n : ℕ) (x : ℝ) := min (Φ x) (n:ℝ)
  have mp (n : ℕ) : MonotoneOn (ψ n) (Ici 0) :=
    fun _ hx _ hy h => min_le_min_right _ (mono hx hy h)
  have mp' (n : ℕ) : Measurable (fun x : ℝ => ψ n (max x 0)) :=
    Monotone.measurable fun x y h =>
      mp n (mem_Ici.mpr (le_max_right x 0)) (mem_Ici.mpr (le_max_right y 0))
        (max_le_max h le_rfl)
  have zp (n : ℕ) : ψ n 0 = 0 := by simp [ψ,zero]
  have nn (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ψ n x :=
    (zp n).symm.le.trans (mp n (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)
  have g (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : ψ n (D*u) ≤ G * ψ n u := by
    unfold ψ
    rcases le_total (Φ u) n with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (growth _ hu)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hg)
  have hi (n : ℕ) (Y : Ω → ℝ) (hy : ∀ x, 0 ≤ Y x) (my : Measurable Y) :
      Integrable (fun x => ψ n (Y x)) P := by
    have eq : (fun x => ψ n (Y x)) = (fun z => ψ n (max z 0)) ∘ Y := by
      ext x
      simp [max_eq_left (hy x)]
    refine (integrable_const (n:ℝ)).mono' ?_ (ae_of_all P fun x => ?_)
    · rw [eq]
      exact ((mp' n).comp my).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_of_nonneg (nn n (hy x))]
      exact min_le_right _ _
  have bound (n : ℕ) : cost P (ψ n) M ≤ ENNReal.ofReal (2*K*G) * cost P Φ L := by
    have hM := hi n M hm mm
    have hL := hi n L hl ml
    have res := comparison_integral hM hL (fun x => nn n (hm x)) (fun x => nn n (hl x))
      gp hk hδ tiny (upper_tail hm hl hc hd hk hδ ht (mp n) (zp n) (g n) gp)
    have b := ENNReal.ofReal_le_ofReal res
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K*G),
      ofReal_integral_eq_lintegral_ofReal hM (ae_of_all P fun x => nn n (hm x)),
      ofReal_integral_eq_lintegral_ofReal hL (ae_of_all P fun x => nn n (hl x))] at b
    exact b.trans (mul_le_mul_of_nonneg_left (lintegral_mono
      (fun x => ENNReal.ofReal_le_ofReal (min_le_left (Φ (L x)) (n:ℝ)))) (by positivity))
  have eq : (fun x => ENNReal.ofReal (Φ (M x))) =
      fun x => ⨆ n, ENNReal.ofReal (ψ n (M x)) := by
    funext x
    obtain ⟨n,hn⟩ := exists_nat_ge (Φ (M x))
    apply le_antisymm
    · exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
    · exact iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  unfold cost
  rw [eq,lintegral_iSup' (fun n => (hi n M hm mm).aemeasurable.ennreal_ofReal)]
  · exact iSup_le bound
  · exact ae_of_all P fun _ _ _ hij =>
      ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hij))

end SomeBounds.Decoupling.TangentGrowth
end
