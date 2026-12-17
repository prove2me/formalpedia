-- Prove2me | Theorems.hex_e9.hex_15.Thm_PrivPrivSPA_local_winner_kernels
-- name    : PrivPrivSPA.local_winner_kernels
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:39:59.845675+00:00
-- url     : https://prove2.me/theorems/e9157660-0aaf-53c6-a267-6621f43efe32
-- title:
--   Winner posteriors with positive upper tails
-- statement:
--   For a symmetric prior with nonconstant maximum, there is a signal interval $(a,b)$ in the bid space on which each designated winner $i$ has a Markov posterior $K_i$. With $\phi_i$ the uniform law on the winner’s region and $\mu_i$ the tie-weighted value prior,
--   $$K_i\circ\phi_i=\mu_i,\qquad \mathbb E_{K_i(s)}v_i=\operatorname{secmax}(s)\quad(\phi_i\text{-a.e.}).$$
--   Each posterior is equivalent to $\mu_i$, and $\mu_i(v_i\ge b)>0$. These last properties preserve possible high values at every signal.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Lemma 3.5, pp. 17–18, Appendix A.1, pp. 27–29. Positive-tail refinement of the local construction.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
import Theorems.hex_8a.hex_85.Thm_PrivPrivSPA_local_mean_kernel
import Theorems.hex_04.hex_4c.Thm_PrivPrivSPA_maximum_mean_and_dispersion
import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
import Theorems.hex_54.hex_8e.Thm_PrivPrivSPA_winner_mean_price_translate
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.local_winner_kernels {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧ ∀ i : Fin N,
      (tieWeightedLaw P i) {v | b ≤ v i} ≠ 0 ∧
      ∃ K : Kernel (Fin N → ℝ) (Fin N → ℝ), IsMarkovKernel K ∧
        K ∘ₘ phiWin a b i = tieWeightedLaw P i ∧
        (∀ s, tieWeightedLaw P i ≪ K s ∧ K s ≪ tieWeightedLaw P i) ∧
        ∀ᵐ s ∂phiWin a b i, interim K s i = secmax s := by sorry
