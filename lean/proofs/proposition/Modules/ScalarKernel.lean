import DensityIntegrable

open MeasureTheory Set

namespace MatrixGammaBernstein

noncomputable def integrand (t s : ℝ) : ℝ := 1 - Real.exp (-(t*s))

theorem integrable_scalar {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    IntegrableOn (fun s => integrand t s * kernel c s) (Ioi 0) := by
  have major := (integrable_min_mul_kernel hc).const_mul (max 1 t)
  apply major.mono'
  · unfold integrand kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    have den := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs' hc))
    have hk : 0 ≤ kernel c s := div_nonneg zero_le_one den.le
    have nonneg : 0 ≤ integrand t s :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hs'.le)))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg nonneg hk)]
    change integrand t s * kernel c s ≤ max 1 t * (min 1 s * kernel c s)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hk
    unfold integrand
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      exact (by linarith [Real.add_one_le_exp (-(t*s))] :
        1 - Real.exp (-(t*s)) ≤ t*s).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 t) hs'.le)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (le_max_left 1 t)

noncomputable def integralKernel (t c : ℝ) : ℝ :=
  ∫ s : ℝ in Ioi 0, integrand t s * kernel c s

theorem integralKernel_scale {t c : ℝ} (hc : 0 < c) :
    integralKernel t c = c * integralKernel (c*t) 1 := by
  unfold integralKernel
  have h := integral_comp_mul_left_Ioi' (fun s : ℝ => integrand t s * kernel c s)
    0 hc
  simp only [mul_zero, smul_eq_mul] at h
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards with s
  unfold integrand kernel
  have ht : t*(c*s) = c*t*s := by ring
  rw [ht, mul_div_cancel_left₀ _ hc.ne', div_one]

end MatrixGammaBernstein
