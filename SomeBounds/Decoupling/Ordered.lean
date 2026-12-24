module

public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

namespace SomeBounds.Decoupling

/-- Sum over ordered tuples of distinct labels. -/
noncomputable def orderedSum {I E : Type*} [Fintype I] [AddCommMonoid E]
    {m : ℕ} (f : (Fin m ↪ I) → E) : E := by
  classical
  exact ∑ i, f i

end SomeBounds.Decoupling
