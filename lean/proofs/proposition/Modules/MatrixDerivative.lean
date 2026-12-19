import GammaIntegral
import MatrixIntegral

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace MatrixGammaBernstein
open Real FAA4

noncomputable def logGamma (c t : ℝ) : ℝ := log (Gamma (1 + c * t))

theorem hasDerivAt_logGamma {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (logGamma c) (c * psi 1 + integralKernel t c) t := by
  have hpos : 0 < 1 + c * t := by positivity
  have h := (hasDerivAt_Gamma_of_pos hpos).log (Gamma_pos_of_pos hpos).ne'
  have hadd : HasDerivAt (fun u : ℝ => 1 + c*u) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have hcomp : HasDerivAt (logGamma c) (psi (1+c*t)*c) t := by
    unfold psi
    change HasDerivAt (logGamma c) (deriv (fun u => log (Gamma u)) (1+c*t)*c) t
    rw [h.deriv]
    unfold logGamma
    simpa only [Function.comp_def] using
      h.comp (h₂ := fun u => log (Gamma u)) t hadd
  have hI := integral_digamma_difference (c*t) (mul_pos hc ht)
  change psi (1+c*t) - psi 1 = _ at hI
  rw [integralKernel_scale hc]
  have hscalar : integralKernel (c*t) 1 = psi (1+c*t) - psi 1 := by
    rw [hI]
    simp [integralKernel, integrand, kernel, div_eq_mul_inv, neg_mul]
  rw [hscalar]
  convert hcomp using 1
  ring

private theorem log_ratio_eventual {m n : ℕ}
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) {t : ℝ} (ht : 0 < t) :
    (fun u => log (((∏ i, Gamma (1+(∑ j, a i j)*u)) *
      (∏ j, Gamma (1+(∑ i, a i j)*u))) /
      (∏ i, ∏ j, Gamma (1+a i j*u)) ^ (2 : ℝ))) =ᶠ[𝓝 t]
      fun u => (∑ i, logGamma (∑ j, a i j) u) +
         (∑ j, logGamma (∑ i, a i j) u) - 2 * ∑ i, ∑ j, logGamma (a i j) u := by
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have gamma_pos {c : ℝ} (hc : 0 ≤ c) : 0 < Gamma (1+c*u) :=
    Gamma_pos_of_pos (by have := mul_nonneg hc (show 0 < u from hu).le; linarith)
  have hr (i : Fin m) : 0 < Gamma (1+(∑ j, a i j)*u) :=
    gamma_pos (Finset.sum_nonneg fun j _ => (ha i j).le)
  have hc (j : Fin n) : 0 < Gamma (1+(∑ i, a i j)*u) :=
    gamma_pos (Finset.sum_nonneg fun i _ => (ha i j).le)
  have hh (i : Fin m) (j : Fin n) : 0 < Gamma (1+a i j*u) :=
    gamma_pos (ha i j).le
  have hR := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hr i
  have hC := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hc j
  have hE (i : Fin m) := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hh i j
  have hA := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hE i
  rw [log_div (mul_pos hR hC).ne' (rpow_pos_of_pos hA 2).ne', log_mul hR.ne' hC.ne',
    log_rpow hA, log_prod (fun i _ => (hr i).ne'), log_prod (fun j _ => (hc j).ne'),
    log_prod (fun i _ => (hE i).ne')]
  simp only [logGamma, log_prod (fun j _ => (hh _ j).ne')]

theorem hasDerivAt_log_ratio {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => log (((∏ i, Gamma (1+(∑ j, a i j)*u)) *
      (∏ j, Gamma (1+(∑ i, a i j)*u))) /
      (∏ i, ∏ j, Gamma (1+a i j*u)) ^ (2 : ℝ)))
      (∫ s, integrand t s ∂(bernsteinMeasure a)) t := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have row (i : Fin m) : 0 < ∑ j, a i j := Finset.sum_pos (fun j _ => ha i j) Finset.univ_nonempty
  have col (j : Fin n) : 0 < ∑ i, a i j := Finset.sum_pos (fun i _ => ha i j) Finset.univ_nonempty
  have hrow := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hasDerivAt_logGamma (row i) ht)
  have hcol := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hasDerivAt_logGamma (col j) ht)
  have hcell (i : Fin m) :=
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hasDerivAt_logGamma (ha i j) ht)
  have hall := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hcell i)
  apply HasDerivAt.congr_of_eventuallyEq _ (log_ratio_eventual a ha ht)
  convert (hrow.add hcol).sub (hall.const_mul 2) using 1
  rw [integral_bernsteinMeasure hm hn a ha ht]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => a i j * psi 1)]
  ring

end MatrixGammaBernstein
