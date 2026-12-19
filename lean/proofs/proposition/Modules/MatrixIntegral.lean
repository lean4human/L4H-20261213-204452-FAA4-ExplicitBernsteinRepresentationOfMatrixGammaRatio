import ScalarKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped BigOperators

namespace MatrixGammaBernstein

theorem integral_bernsteinMeasure {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) {t : ℝ} (ht : 0 < t) :
    (∫ s, integrand t s ∂(bernsteinMeasure a)) =
      (∑ i, integralKernel t (∑ j, a i j)) + (∑ j, integralKernel t (∑ i, a i j)) -
        2 * ∑ i, ∑ j, integralKernel t (a i j) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := volume.restrict (Ioi (0 : ℝ))
  have row (i : Fin m) : Integrable (fun s => integrand t s * kernel (∑ j, a i j) s) μ :=
    integrable_scalar ht (Finset.sum_pos (fun j _ => ha i j) Finset.univ_nonempty)
  have col (j : Fin n) : Integrable (fun s => integrand t s * kernel (∑ i, a i j) s) μ :=
    integrable_scalar ht (Finset.sum_pos (fun i _ => ha i j) Finset.univ_nonempty)
  have cell (i : Fin m) (j : Fin n) : Integrable (fun s => integrand t s * kernel (a i j) s) μ :=
    integrable_scalar ht (ha i j)
  have rs := integrable_finsetSum Finset.univ (fun i _ => row i)
  have cs := integrable_finsetSum Finset.univ (fun j _ => col j)
  have cells (i : Fin m) := integrable_finsetSum Finset.univ (fun j _ => cell i j)
  have es := integrable_finsetSum Finset.univ (fun i _ => cells i)
  unfold bernsteinMeasure integralKernel
  rw [integral_withDensity_eq_integral_toReal_smul
    (f_meas := by unfold density kernel; fun_prop)
    (hf_lt_top := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ s, ((∑ i, integrand t s * kernel (∑ j, a i j) s) +
          (∑ j, integrand t s * kernel (∑ i, a i j) s) -
          2 * ∑ i, ∑ j, integrand t s * kernel (a i j) s) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      have hD : 0 ≤ density a s := matrix_density_nonneg hm hn a ha hs'
      rw [ENNReal.toReal_ofReal hD, smul_eq_mul, mul_comm]
      simp only [density, mul_sub, mul_add, Finset.mul_sum, mul_left_comm (integrand t s) 2]
    _ = _ := by
      let R := fun s => ∑ i, integrand t s * kernel (∑ j, a i j) s
      let C := fun s => ∑ j, integrand t s * kernel (∑ i, a i j) s
      let E := fun s => ∑ i, ∑ j, integrand t s * kernel (a i j) s
      change (∫ s, (R + C) s - 2 * E s ∂μ) = _
      rw [integral_sub (rs.add cs) (es.const_mul 2)]
      change (∫ s, R s + C s ∂μ) - (∫ s, 2 * E s ∂μ) = _
      rw [integral_add rs cs, integral_const_mul]
      dsimp [R, C, E]
      rw [integral_finsetSum _ (fun i _ => row i), integral_finsetSum _ (fun j _ => col j),
        integral_finsetSum _ (fun i _ => cells i)]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j _ => cell i j)

end MatrixGammaBernstein
