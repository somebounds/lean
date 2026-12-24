import SomeBounds.Chaining.GenericChaining.AdmissibleChain

/-!
# A common chain for two distances

At level n + 1 the budget pays for pairs of level n representatives.
Within each joint fiber, minimize the weighted sum of the two errors.
The root repeats level one, whose only fiber is the whole set.
-/

open Finset
open scoped Classical
namespace GenericChaining

variable {E : Type*} {T : Finset E} {π q : ℕ → E → E}

/-- One map can serve two pseudometrics pulled back along `f` and `g`.
The weights may vary with the level. The bound is pointwise, so callers
can sum it over any interval of levels. -/
theorem Admissible.common {F G : Type*} [PseudoMetricSpace F] [PseudoMetricSpace G]
    (hp : Admissible T π) (hq : Admissible T q) (f : E → F) (g : E → G)
    (u v : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) :
    ∃ r, Admissible T r ∧ r 0 = r 1 ∧ ∀ n, ∀ x ∈ T,
      π n (r (n+1) x) = π n x ∧ q n (r (n+1) x) = q n x ∧
      u n * dist (f x) (f (r (n+1) x)) + v n * dist (g x) (g (r (n+1) x)) ≤
        2 * (u n * dist (f x) (f (π n x)) + v n * dist (g x) (g (q n x))) := by
  have ht : T.Nonempty := image_nonempty.mp (card_pos.mp (by rw [hp.root]; decide))
  let pair (n : ℕ) (x : E) := (π n x, q n x)
  let cost (n : ℕ) (z : E × E) (x : E) :=
    u n * dist (f x) (f z.1) + v n * dist (g x) (g z.2)
  have pick (n : ℕ) (z : E × E) :
      ∃ y, ∀ x ∈ T, pair n x = z → y ∈ T ∧ pair n y = z ∧ cost n z y ≤ cost n z x := by
    let s := T.filter fun x => pair n x = z
    by_cases hs : s.Nonempty
    · obtain ⟨y, hy, hmin⟩ := s.exists_min_image (cost n z) hs
      obtain ⟨hyT, he⟩ := mem_filter.mp hy
      exact ⟨y, fun x hx h => ⟨hyT, he, hmin x (mem_filter.mpr ⟨hx, h⟩)⟩⟩
    · exact ⟨ht.choose, fun x hx h => (hs ⟨x, mem_filter.mpr ⟨hx, h⟩⟩).elim⟩
  choose a ha using pick
  let r (k : ℕ) (x : E) := a (k-1) (pair (k-1) x)
  have size (n : ℕ) :
      (T.image (r (n+1))).card ≤ (T.image (π n)).card * (T.image (q n)).card := by
    let pairs := T.image (π n) ×ˢ T.image (q n)
    calc
      _ ≤ (pairs.image (a n)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact mem_image.mpr ⟨pair n x, mem_product.mpr
          ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩, rfl⟩
      _ ≤ pairs.card := card_image_le
      _ = _ := card_product _ _
  have root : (T.image (r 0)).card = 1 := by
    exact le_antisymm (by simpa only [hp.root, hq.root, one_mul] using size 0)
      (card_pos.mpr (ht.image _))
  refine ⟨r, ⟨?_, root, ?_, ?_⟩, rfl, ?_⟩
  · exact fun k x hx => (ha (k-1) _ x hx rfl).1
  · rintro (_ | n)
    · rw [root]
      exact le_trans (by decide : 1 ≤ 2) (two_le_capacity _)
    · rw [capacity_succ]
      exact (size n).trans (Nat.mul_le_mul (hp.size n) (hq.size n))
  · obtain ⟨N, hN⟩ := hp.exact_from
    refine ⟨N+1, fun k hk x hx => ?_⟩
    have hn : N ≤ k-1 := by omega
    obtain ⟨hy, he, _⟩ := ha (k-1) _ x hx rfl
    exact (hN _ hn _ hy).symm.trans ((congrArg Prod.fst he).trans (hN _ hn x hx))
  · intro n x hx
    obtain ⟨_, he, hmin⟩ := ha n _ x hx rfl
    refine ⟨congrArg Prod.fst he, congrArg Prod.snd he, ?_⟩
    let y := r (n+1) x
    change u n * dist (f y) (f (π n x)) + v n * dist (g y) (g (q n x)) ≤
      u n * dist (f x) (f (π n x)) + v n * dist (g x) (g (q n x)) at hmin
    linarith only [hmin, mul_le_mul_of_nonneg_left
      (dist_triangle_right (f x) (f y) (f (π n x))) (hu n),
      mul_le_mul_of_nonneg_left (dist_triangle_right (g x) (g y) (g (q n x))) (hv n)]

end GenericChaining
