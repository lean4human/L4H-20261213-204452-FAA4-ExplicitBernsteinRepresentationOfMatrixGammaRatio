import Mathlib

namespace FAA4
open Real Set Filter Topology

noncomputable def psi (x : ℝ) : ℝ := deriv (log ∘ Gamma) x

theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x+1) = psi x + x⁻¹ := by
  have hg := ((hasDerivAt_Gamma_of_pos hx).log (Gamma_pos_of_pos hx).ne')
  have h := hg.add ((hasDerivAt_id x).log hx.ne')
  have he : (fun t => log (Gamma (t+1))) =ᶠ[nhds x]
      fun t => log (Gamma t) + log t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [Gamma_add_one ht.ne',log_mul ht.ne' (Gamma_pos_of_pos ht).ne',add_comm]
  have h' := (h.congr_of_eventuallyEq he).deriv
  have ha : deriv (fun t => log (Gamma (t+1))) x = psi (x+1) := by
    have hz := (hasDerivAt_Gamma_of_pos (show 0 < x+1 by linarith)).log
      (Gamma_pos_of_pos (show 0 < x+1 by linarith)).ne'
    change _ = deriv (fun t => log (Gamma t)) (x+1)
    rw [hz.deriv]
    simpa [Function.comp_def] using (hz.comp x ((hasDerivAt_id x).add_const 1)).deriv
  rw [ha] at h'
  change _ = deriv (fun t => log (Gamma t)) x + x⁻¹
  rw [hg.deriv]
  simpa [one_div] using h'

theorem psi_monotone : MonotoneOn psi (Ioi 0) := by
  apply convexOn_log_Gamma.monotoneOn_deriv
  intro x hx
  exact ((hasDerivAt_Gamma_of_pos hx).log (Gamma_pos_of_pos hx).ne').differentiableAt

theorem psi_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x+n) = psi x + ∑ i ∈ Finset.range n, (x+i)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, psi_add_one (by positivity), ih, Finset.sum_range_succ]
    ring

theorem tendsto_psi_difference (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => psi (1+x+n)-psi (1+n)) atTop (𝓝 0) := by
  obtain ⟨k,hk⟩ := exists_nat_gt x
  have hb (n : ℕ) : psi (1+x+n)-psi (1+n) ≤ (k:ℝ)/(1+n) := by
    have h := psi_monotone (show 1+x+(n:ℝ) ∈ Ioi (0:ℝ) by
      simp only [mem_Ioi]; positivity) (show 1+(n:ℝ)+k ∈ Ioi (0:ℝ) by
      simp only [mem_Ioi]; positivity)
      (show 1+x+(n:ℝ) ≤ 1+(n:ℝ)+k by linarith)
    rw [psi_shift (show 0 < 1+(n:ℝ) by positivity) k] at h
    have hs : (∑ i ∈ Finset.range k, (1+(n:ℝ)+i)⁻¹) ≤ (k:ℝ)/(1+n) := by
      calc
        _ ≤ ∑ _i ∈ Finset.range k, (1+(n:ℝ))⁻¹ :=
          Finset.sum_le_sum fun i _ => inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) i])
        _ = _ := by simp [div_eq_mul_inv]
    linarith
  have hpos (n : ℕ) : 0 ≤ psi (1+x+n)-psi (1+n) := by
    apply sub_nonneg.mpr
    apply psi_monotone
    · show 0 < 1+(n:ℝ); positivity
    · show 0 < 1+x+(n:ℝ); positivity
    · linarith
  have htop : Tendsto (fun n : ℕ => (1:ℝ)+n) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => (k:ℝ)/(1+n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul htop.inv_tendsto_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz hpos hb

theorem hasSum_psi_difference (x : ℝ) (hx : 0 < x) :
    HasSum (fun i : ℕ => (1+(i:ℝ))⁻¹-(1+x+i)⁻¹) (psi (1+x)-psi 1) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => sub_nonneg.mpr
    (inv_anti₀ (by positivity) (by linarith))) _).mpr
  have hc : Tendsto (fun _ : ℕ => psi (1+x)-psi 1) atTop (𝓝 (psi (1+x)-psi 1)) := tendsto_const_nhds
  have hz := hc.sub (tendsto_psi_difference x hx)
  simp only [sub_zero] at hz
  convert hz using 1
  ext n
  rw [Finset.sum_sub_distrib,psi_shift (by positivity : 0 < 1+x),psi_shift one_pos]
  ring

end FAA4
