import Mathlib

-- deliberately false: every real number is positive
theorem bogus (x : ℝ) : x > 0 := by
  nlinarith
