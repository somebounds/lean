import SomeBounds.Interfaces.SubGaussian

open MeasureTheory

example {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v t : ℝ}
    (h : SomeBounds.SubGaussian.IsSubGaussian P X v)
    (ht : 0 ≤ t) :
    P.real {ω | t ≤ |X ω|} ≤
      2 * Real.exp (-t^2 / (2 * v)) :=
  SomeBounds.SubGaussian.tail_two_sided h ht
