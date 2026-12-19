import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace MatrixGammaBernstein

noncomputable def kernel (c s : ℝ) : ℝ := 1 / (Real.exp (s / c) - 1)

theorem kernel_scale_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    kernel a s ≤ (a / b) * kernel b s := by
  have hb := ha.trans_le hab
  let t := a / b
  have ht : 0 < t := div_pos ha hb
  have ht1 : t ≤ 1 := (div_le_one hb).mpr hab
  have hform : t * (s/a) + (1-t) * 0 = s/b := by dsimp [t]; field_simp; ring
  have hx : Real.exp (s/b) ≤ t * Real.exp (s/a) + (1-t) := by
    have h := convexOn_exp.2 (Set.mem_univ (s/a)) (Set.mem_univ (0 : ℝ)) ht.le
      (sub_nonneg.mpr ht1) (show t+(1-t)=1 by ring)
    simpa only [smul_eq_mul, hform, Real.exp_zero, mul_one] using h
  have hdA : 0 < Real.exp (s/a) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs ha))
  have hdB : 0 < Real.exp (s/b) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hs hb))
  unfold kernel
  have equality : t * (1 / (Real.exp (s/b) - 1)) = t / (Real.exp (s/b) - 1) := by ring
  change 1 / (Real.exp (s/a)-1) ≤ t * (1 / (Real.exp (s/b)-1))
  rw [equality, div_le_div_iff₀ hdA hdB]
  nlinarith only [hx]

theorem kernel_sum_le {ι : Type*} (F : Finset ι) (a : ι → ℝ)
    (hn : F.Nonempty) (ha : ∀ i ∈ F, 0 < a i) {s : ℝ} (hs : 0 < s) :
    ∑ i ∈ F, kernel (a i) s ≤ kernel (∑ i ∈ F, a i) s := by
  let b := ∑ i ∈ F, a i
  have hb : 0 < b := Finset.sum_pos ha hn
  calc
    _ ≤ ∑ i ∈ F, (a i / b) * kernel b s := Finset.sum_le_sum (fun i hi =>
      kernel_scale_le (ha i hi) (Finset.single_le_sum (fun j hj => (ha j hj).le) hi) hs)
    _ = kernel b s := by rw [← Finset.sum_mul, ← Finset.sum_div]; change b / b * _ = _; simp [hb.ne']

theorem matrix_density_nonneg {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 < a i j) {s : ℝ} (hs : 0 < s) :
    0 ≤ (∑ i, kernel (∑ j, a i j) s) + (∑ j, kernel (∑ i, a i j) s) -
      2 * ∑ i, ∑ j, kernel (a i j) s := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have row : (∑ i, ∑ j, kernel (a i j) s) ≤ ∑ i, kernel (∑ j, a i j) s :=
    Finset.sum_le_sum (fun i _ => kernel_sum_le _ _ Finset.univ_nonempty (fun j _ => ha i j) hs)
  have column : (∑ j, ∑ i, kernel (a i j) s) ≤ ∑ j, kernel (∑ i, a i j) s :=
    Finset.sum_le_sum (fun j _ => kernel_sum_le _ _ Finset.univ_nonempty (fun i _ => ha i j) hs)
  rw [Finset.sum_comm] at column
  linarith

end MatrixGammaBernstein
