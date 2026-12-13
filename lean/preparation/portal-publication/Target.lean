import Mathlib

def wishpool_target_prop : Prop := (
∀ (m n : ℕ) (lam : Fin m → Fin n → ℝ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (ρ : ℝ),
    0 < m →
    0 < n →
    (∀ i j, 0 < lam i j) →
    (∀ i, α i = Finset.sum Finset.univ (fun j => lam i j)) →
    (∀ j, β j = Finset.sum Finset.univ (fun i => lam i j)) →
    ρ = 2 →
    let f : ℝ → ℝ := fun t =>
      (Finset.prod Finset.univ (fun i => Real.Gamma (1 + α i * t)) *
        Finset.prod Finset.univ (fun j => Real.Gamma (1 + β j * t))) /
        Real.rpow
          (Finset.prod Finset.univ (fun i =>
            Finset.prod Finset.univ (fun j => Real.Gamma (1 + lam i j * t)))) ρ
    let expKernel : ℝ → ℝ → ℝ := fun c s => 1 / (Real.exp (s / c) - 1)
    let density : ℝ → ℝ := fun s =>
      Finset.sum Finset.univ (fun i => expKernel (α i) s) +
        Finset.sum Finset.univ (fun j => expKernel (β j) s) -
        ρ * Finset.sum Finset.univ (fun i =>
          Finset.sum Finset.univ (fun j => expKernel (lam i j) s))
    let σ : MeasureTheory.Measure ℝ :=
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun s => ENNReal.ofReal (density s))
    let a : ℝ := 0
    let b : ℝ := 0
    0 ≤ a ∧ 0 ≤ b ∧
      (∀ s : ℝ, 0 < s → 0 ≤ density s) ∧
      MeasureTheory.Integrable (fun s : ℝ => min 1 s) σ ∧
      (∀ t : ℝ, 0 < t →
        let integrand : ℝ → ℝ := fun s => 1 - Real.exp (-(t * s))
        MeasureTheory.Integrable integrand σ ∧
          HasDerivAt (fun u => Real.log (f u))
            (a + b * t + MeasureTheory.integral σ integrand) t)
)
