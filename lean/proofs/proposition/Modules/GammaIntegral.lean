import GammaDifference

namespace FAA4
open Real Set MeasureTheory

private noncomputable def term (x : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  exp (-(1+(i:ℝ))*t) - exp (-(1+x+i)*t)

private theorem integrable_term (x : ℝ) (hx : 0 < x) (i : ℕ) :
    IntegrableOn (term x i) (Ioi 0) := by
  exact (integrableOn_exp_mul_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) i] : -(1+(i:ℝ)) < 0) 0).sub
    (integrableOn_exp_mul_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) i] : -(1+x+i) < 0) 0)

private theorem integral_term (x : ℝ) (hx : 0 < x) (i : ℕ) :
    (∫ t in Ioi 0,term x i t) = (1+(i:ℝ))⁻¹-(1+x+i)⁻¹ := by
  have ha : -(1+(i:ℝ)) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hb : -(1+x+i) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  unfold term
  rw [integral_sub (integrableOn_exp_mul_Ioi ha 0) (integrableOn_exp_mul_Ioi hb 0),
    integral_exp_mul_Ioi ha, integral_exp_mul_Ioi hb]
  simp only [mul_zero, exp_zero, div_neg, neg_div, neg_neg, one_div]

private theorem term_nonneg {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (i : ℕ) :
    0 ≤ term x i t := by
  apply sub_nonneg.mpr
  apply exp_le_exp.mpr
  nlinarith only [mul_nonneg hx.le ht.le]

private theorem tsum_term (x t : ℝ) (ht : 0 < t) :
    (∑' i, term x i t) = (1-exp (-x*t))/(exp t-1) := by
  have hratio : ‖exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_zero]
    exact exp_lt_exp.mpr (by linarith)
  have hseries := (hasSum_geometric_of_norm_lt_one hratio).mul_left
    (exp (-t)*(1-exp (-x*t)))
  have hterm (i : ℕ) :
      exp (-t)*(1-exp (-x*t))*exp (-t)^i = term x i t := by
    rw [← exp_nat_mul]
    unfold term
    rw [mul_sub,mul_one,sub_mul,← exp_add,← exp_add,← exp_add]
    congr 1 <;> ring_nf
  rw [hseries.congr_fun (fun i => (hterm i).symm) |>.tsum_eq]
  have hn : exp t-1 ≠ 0 := by
    have h : 1 < exp t := by simpa using exp_lt_exp.mpr ht
    linarith
  rw [exp_neg]
  have hne : exp t ≠ 0 := (exp_pos _).ne'
  field_simp

theorem integral_digamma_difference (x : ℝ) (hx : 0 < x) :
    psi (1+x)-psi 1 = ∫ t in Ioi 0, (1-exp (-x*t))/(exp t-1) := by
  have hnorm (i : ℕ) : (∫ t in Ioi 0, ‖term x i t‖) =
      ((1+(i:ℝ))⁻¹-(1+x+i)⁻¹) := by
    rw [← integral_term x hx i]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
      Real.norm_of_nonneg (term_nonneg hx ht i)
  have hs := hasSum_psi_difference x hx
  have h := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi (0:ℝ))) (integrable_term x hx)
    (by simpa only [hnorm] using hs.summable)
  simp only [integral_term x hx] at h
  rw [← hs.tsum_eq,h]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => tsum_term x t ht

end FAA4
