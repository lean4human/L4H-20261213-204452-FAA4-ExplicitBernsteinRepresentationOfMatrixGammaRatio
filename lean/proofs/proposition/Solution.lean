import Target
import MatrixDerivative

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro m n a α β ρ hm hn ha hα hβ hρ
  subst ρ
  have hα' : α = fun i => ∑ j, a i j := funext hα
  have hβ' : β = fun j => ∑ i, a i j := funext hβ
  subst α β
  dsimp
  refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩
  · exact fun s hs => MatrixGammaBernstein.matrix_density_nonneg hm hn a ha hs
  · exact MatrixGammaBernstein.integrable_min_bernsteinMeasure hm hn a ha
  · intro t ht
    simp only [zero_mul, zero_add]
    exact ⟨MatrixGammaBernstein.integrable_one_sub_exp_bernsteinMeasure hm hn a ha ht,
      MatrixGammaBernstein.hasDerivAt_log_ratio hm hn a ha ht⟩
