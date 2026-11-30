-- Prove2me | solution 1 for quadratic_neumann_first_index_distinct_centered_original_tail_from_diagonal_decoupled_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-06-14T02:32:35.431561+00:00
-- url     : https://prove2.me/submissions/5ac18dc3-0462-43b0-89ed-eda181bef457

import Theorems.hex_f8.hex_76.Thm_quadratic_neumann_first_index_distinct_centered_original_tail_from_diagonal_decoupled_tail
import Theorems.hex_53.hex_07.Thm_quadratic_neumann_first_index_distinct_centered_diagonal_decoupled_equals_original
import Theorems.hex_3b.hex_0e.Thm_bernoulli_event_probability_mono

open MatrixCompletion

/-- Prove the original-tail transfer for the centered `ω₁ ≠ ω₂ = ω₃`
quadratic term from the diagonal-coupling identity and event monotonicity. -/
theorem solution
    {n₁ n₂ r : Nat} {M : Matrix (Fin n₁) (Fin n₂) ℝ}
    (S : SVD M r) (p bound lower : ℝ) :
    0 ≤ p → p ≤ 1 →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm
            (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
              Omega Omega S p) ≤ bound) ≥ lower →
    bernoulliEventProb p
        (fun Omega =>
          spectralNorm
            (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
            bound) ≥ lower := by
  intro hp0 hp1 hDiagProb
  have hMono :
      bernoulliEventProb p
          (fun Omega =>
            spectralNorm
              (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
                Omega Omega S p) ≤ bound) ≤
        bernoulliEventProb p
          (fun Omega =>
            spectralNorm
              (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
              bound) :=
    bernoulli_event_probability_mono p
      (fun Omega =>
        spectralNorm
          (quadraticNeumannFirstIndexDistinctCenteredDecoupledContribution
            Omega Omega S p) ≤ bound)
      (fun Omega =>
        spectralNorm
          (quadraticNeumannFirstIndexDistinctCenteredContribution Omega S p) ≤
          bound)
      hp0 hp1
      (by
        intro Omega hOmega
        simpa
          [quadratic_neumann_first_index_distinct_centered_diagonal_decoupled_equals_original
            Omega S p] using hOmega)
  linarith

