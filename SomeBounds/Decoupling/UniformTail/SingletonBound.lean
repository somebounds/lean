import SomeBounds.Decoupling.UniformTail.SingletonSlots
import SomeBounds.Decoupling.UniformTail.DistinctLabels

/-! The 2^s nonzero terms suffice even for a countably infinite class. -/
noncomputable section
open MeasureTheory Finset
open scoped Classical ENNReal
namespace SomeBounds.Decoupling.Singletons
open Rectangular

variable {s k : ℕ}

theorem witness {f : (Fin (s+1) ↪ Fin k ⊕ Fin s) → ℝ} (hs : Symmetric f) {t : ℝ}
    (ht : 2^s * t / (s+1).factorial ≤ ‖rectangle color (fun _ => true) f‖) :
    ∃ a, t ≤ ‖ordinary (active k a) f‖ := by
  by_contra! hn
  have h : ‖((s+1).factorial : ℝ) • rectangle color (fun _ => true) f‖ < 2^s * t := by
    rw [← reduced f hs]
    apply lt_of_le_of_lt (norm_sum_le _ _)
    calc
      _ < ∑ _ : Fin s → Bool, t := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun a _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_weight, one_mul]
        exact hn a
      _ = _ := by simp
  rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] at h
  exact h.not_ge ((div_le_iff₀ (by positivity : 0 < ((s+1).factorial : ℝ))).mp ht)

variable {H : Type*}

/-- The largest of finitely many ordinary suprema suffices even if no
single kernel attains the rectangular supremum. -/
theorem class_witness (f : H → (Fin (s+1) ↪ Fin k ⊕ Fin s) → ℝ) (hs : ∀ l, Symmetric (f l)) {t : ℝ}
    (ht : ENNReal.ofReal (2^s * t / (s+1).factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle color (fun _ => true) (f l)‖) :
    ∃ a, ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary (active k a) (f l)‖ := by
  let M (a : Fin s → Bool) := ⨆ l, ENNReal.ofReal ‖ordinary (active k a) (f l)‖
  obtain ⟨a,_,ha⟩ := exists_max_image univ M univ_nonempty
  refine ⟨a, ?_⟩
  change ENNReal.ofReal t ≤ M a
  by_contra! hn
  have hp : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt hn)
  have hf : M a ≠ ∞ := (hn.trans_le le_top).ne
  have hl := (ENNReal.toReal_lt_toReal hf ENNReal.ofReal_ne_top).mpr hn
  rw [ENNReal.toReal_ofReal hp.le] at hl
  obtain ⟨u,hu,hut⟩ := exists_between hl
  have hlt : ENNReal.ofReal (2^s * u / (s+1).factorial) <
      ENNReal.ofReal (2^s * t / (s+1).factorial) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hut (by positivity)) (by positivity)
  apply hlt.not_ge
  refine ht.trans (iSup_le fun l => ENNReal.ofReal_le_ofReal ?_)
  by_contra! hc
  obtain ⟨b,hb⟩ := witness (hs l) hc.le
  have hm : ENNReal.ofReal ‖ordinary (active k b) (f l)‖ ≤ M a := by
    apply le_trans _ (ha b (mem_univ b))
    exact le_iSup (fun l => ENNReal.ofReal ‖ordinary (active k b) (f l)‖) l
  exact hu.not_ge (hb.trans ((ENNReal.ofReal_le_iff_le_toReal hf).mp hm))

variable {S : Type*} [MeasurableSpace S]
  (ν : Measure S) [IsProbabilityMeasure ν]

theorem at_length (k : ℕ) {h : H → (Fin (s+1) → S) → ℝ}
    (hs : ∀ l x (p : Equiv.Perm (Fin (s+1))), h l (x ∘ p) = h l x)
    (t : ℝ) {B : ℝ≥0∞}
    (hb : ∀ n, k ≤ n → n ≤ k+s →
      law (Fin n) ν {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn n (h l) x‖} ≤ B) :
    law (Fin k ⊕ Fin s) ν {x | ENNReal.ofReal (2^s * t / (s+1).factorial) ≤
      ⨆ l, ENNReal.ofReal ‖rectangle color (fun _ => true) (entries (h l) x)‖} ≤ 2^s * B := by
  let A (a : Fin s → Bool) := {x : Fin k ⊕ Fin s → S |
    ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖ordinary (active k a) (entries (h l) x)‖}
  have ha (a : Fin s → Bool) : law (Fin k ⊕ Fin s) ν (A a) ≤ B := by
    let W := active k a
    let u : Fin W.card ↪ Fin k ⊕ Fin s :=
      W.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ W))
    simp only [A,ordinary_extract]
    exact ((PairLabels.sample_law ν u).measure_preimage_le
      {x | ENNReal.ofReal t ≤ ⨆ l, ENNReal.ofReal ‖sumOn W.card (h l) x‖}).trans
      (hb _ (active_size k a).1 (active_size k a).2)
  calc
    _ ≤ law (Fin k ⊕ Fin s) ν (⋃ a, A a) := by
      apply measure_mono
      intro x hx
      exact Set.mem_iUnion.mpr (class_witness (fun l => entries (h l) x)
        (fun l i p => hs l (x ∘ i) p) hx)
    _ ≤ ∑' a, law (Fin k ⊕ Fin s) ν (A a) := measure_iUnion_le A
    _ ≤ ∑ _ : Fin s → Bool, B := by rw [tsum_fintype]; exact sum_le_sum fun a _ => ha a
    _ = _ := by simp

end SomeBounds.Decoupling.Singletons
end
