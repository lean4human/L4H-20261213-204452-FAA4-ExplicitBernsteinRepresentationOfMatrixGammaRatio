import KernelPositive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped BigOperators

namespace MatrixGammaBernstein

theorem min_mul_kernel_le {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    min 1 s * kernel c s ≤ (2*c) * Real.exp (-s/(2*c)) := by
  let x := s/(2*c)
  have hx : 0 < x := div_pos hs (by positivity)
  have hexp : 0 < Real.exp x := Real.exp_pos _
  have hdec : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hg : x ≤ Real.exp x - Real.exp (-x) := by linarith [Real.add_one_le_exp x]
  have hh : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hc2 : 0 < 2*c := by positivity
  have hs' : s / c = x + x := by dsimp [x]; ring
  have denominator : 0 < Real.exp (s/c) - 1 := by
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hc))
  calc
    min 1 s * kernel c s ≤ s * kernel c s := by
      apply mul_le_mul_of_nonneg_right (min_le_right _ _)
      exact div_nonneg zero_le_one denominator.le
    _ = s / (Real.exp (s/c) - 1) := by unfold kernel; ring
    _ ≤ (2*c) * Real.exp (-x) := by
      apply (div_le_iff₀ denominator).mpr
      have hinv : Real.exp (-x) * (Real.exp (s/c)-1) = Real.exp x - Real.exp (-x) := by
        rw [mul_sub, mul_one, ← Real.exp_add, hs']
        congr 2
        ring
      rw [mul_assoc, hinv]
      have hxx : 2*c*x = s := by dsimp [x]; field_simp
      exact hxx ▸ mul_le_mul_of_nonneg_left hg hc2.le
    _ = _ := by rw [show -x = -s/(2*c) by simp [x, neg_div]]

theorem integrable_min_mul_kernel {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => min 1 s * kernel c s) (Ioi 0) := by
  have slope : -(1 / (2*c)) < 0 := neg_neg_of_pos (by positivity)
  have major : IntegrableOn (fun s : ℝ => (2*c) * Real.exp (-(1/(2*c))*s)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi slope 0).const_mul _
  apply major.mono'
  · apply Measurable.aestronglyMeasurable
    unfold kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have den : 0 < Real.exp (s/c) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs' hc))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_one hs'.le)
      (show 0 ≤ kernel c s from div_nonneg zero_le_one den.le))]
    convert min_mul_kernel_le hc hs' using 3
    ring

end MatrixGammaBernstein
