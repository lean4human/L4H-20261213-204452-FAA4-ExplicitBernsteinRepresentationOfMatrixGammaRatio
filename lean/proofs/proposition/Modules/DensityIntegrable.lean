import KernelIntegrable

open MeasureTheory Set
open scoped BigOperators

namespace MatrixGammaBernstein

noncomputable def density {m n : ℕ} (a : Fin m → Fin n → ℝ) (s : ℝ) : ℝ :=
  (∑ i, kernel (∑ j, a i j) s) + (∑ j, kernel (∑ i, a i j) s) -
    2 * ∑ i, ∑ j, kernel (a i j) s

noncomputable def bernsteinMeasure {m n : ℕ} (a : Fin m → Fin n → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun s => ENNReal.ofReal (density a s))

theorem integrable_min_bernsteinMeasure {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) :
    Integrable (fun s : ℝ => min 1 s) (bernsteinMeasure a) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have row (i : Fin m) : 0 < ∑ j, a i j := Finset.sum_pos (fun j _ => ha i j) Finset.univ_nonempty
  have col (j : Fin n) : 0 < ∑ i, a i j := Finset.sum_pos (fun i _ => ha i j) Finset.univ_nonempty
  have hr : IntegrableOn (fun s => ∑ i, min 1 s * kernel (∑ j, a i j) s) (Ioi 0) :=
    integrable_finsetSum _ (fun i _ => integrable_min_mul_kernel (row i))
  have hc : IntegrableOn (fun s => ∑ j, min 1 s * kernel (∑ i, a i j) s) (Ioi 0) :=
    integrable_finsetSum _ (fun j _ => integrable_min_mul_kernel (col j))
  have ha' : IntegrableOn (fun s => ∑ i, ∑ j, min 1 s * kernel (a i j) s) (Ioi 0) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      integrable_min_mul_kernel (ha i j)))
  unfold bernsteinMeasure
  rw [integrable_withDensity_iff (hf := by unfold density kernel; fun_prop)
    (hflt := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply ((hr.add hc).sub (ha'.const_mul 2)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : 0 < s := hs
  have hnonneg : 0 ≤ density a s := matrix_density_nonneg hm hn a ha hs'
  rw [ENNReal.toReal_ofReal hnonneg]
  simp only [density, mul_sub, mul_add, Finset.mul_sum, Pi.sub_apply, Pi.add_apply, mul_left_comm 2 (min 1 s)]


theorem integrable_one_sub_exp_bernsteinMeasure {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ => 1 - Real.exp (-(t * s))) (bernsteinMeasure a) := by
  have major := (integrable_min_bernsteinMeasure hm hn a ha).const_mul (max 1 t)
  apply major.mono'
  · exact (show Measurable (fun s : ℝ => 1 - Real.exp (-(t * s))) by fun_prop).aestronglyMeasurable
  · have ae_positive : ∀ᵐ s ∂(bernsteinMeasure a), s ∈ Ioi (0 : ℝ) :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [ae_positive] with s hs
    have hs' : 0 < s := hs
    have hts : 0 ≤ t * s := mul_nonneg ht.le hs'.le
    have nonneg : 0 ≤ 1 - Real.exp (-(t*s)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hts))
    rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
    change 1 - Real.exp (-(t*s)) ≤ max 1 t * min 1 s
    by_cases h : s ≤ 1
    · rw [min_eq_right h]
      exact (by linarith [Real.add_one_le_exp (-(t*s))] :
        1 - Real.exp (-(t*s)) ≤ t*s).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 t) hs'.le)
    · rw [min_eq_left (le_of_not_ge h), mul_one]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (le_max_left 1 t)

end MatrixGammaBernstein
