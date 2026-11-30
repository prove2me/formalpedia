-- Prove2me | Theorems.hex_f3.hex_56.Thm_ExactDFT_epsilonUpperBound
-- name    : ExactDFT.epsilonUpperBound
-- status  : Open
-- author  : @LG
-- created : 2026-11-30T00:25:17.236842+00:00
-- url     : https://prove2.me/theorems/f3561480-cc3b-519e-b018-fd16e280f27f
-- title:
--   Known epsilon-dependent exact DFT upper bound
-- statement:
--   For every $\varepsilon>0$, there is a constant $C_\varepsilon>0$ such that for every length $n\ge2$, the exact unnormalized DFT has a binary complex linear circuit using at most $C_\varepsilon n(1+\log_2 n)^{1/2+\varepsilon}$ gates. The coefficients are unrestricted complex numbers, and the constant is independent of $n$ but may depend on $\varepsilon$.
-- source:
--   OpenAI, *The logarithmic exponent of finite Fourier transforms*, Theorem 1.1, 24 November 2026, https://github.com/openai/math/blob/main/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf, Theorem 1.1, specialized to the cyclic group of order $n$ and the complex field.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem epsilonUpperBound :
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 2 ≤ n →
          ∃ s : ℕ, ∃ p : Circuit ℂ (Fin n) (Fin n) s,
            p.matrix = dftMatrix n ∧
            (s : ℝ) ≤ C * (n : ℝ) *
              (1 + Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 2 + ε) := by
  sorry

end ExactDFT
