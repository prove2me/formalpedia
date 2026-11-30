-- Prove2me | Theorems.hex_e1.hex_73.Thm_MathlibGap_ae_linearIndependent_castLE
-- name    : MathlibGap.ae_linearIndependent_castLE
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-28T18:09:26.498025+00:00
-- url     : https://prove2.me/theorems/e173adc0-e176-48a6-8664-b4f40fedb172
-- title:
--   Independent draws from a measure charging no proper subspace are almost surely in general position
-- statement:
--   Let $\mu$ be a probability measure on a finite-dimensional real vector space $E$ that gives zero mass to every proper subspace. Let $n$ and $k \le \min(n, \dim E)$ be natural numbers. If $v_1, \dots, v_n$ are independent with law $\mu$, then almost surely $v_1, \dots, v_k$ are linearly independent.

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace MathlibGap

lemma ae_linearIndependent_castLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ V : Submodule ℝ E, V ≠ ⊤ → μ V = 0) :
    ∀ (n k : ℕ) (hk : k ≤ n), k ≤ Module.finrank ℝ E →
      ∀ᵐ v ∂(Measure.pi fun _ : Fin n => μ),
        LinearIndependent ℝ (fun j : Fin k => v (Fin.castLE hk j)) := by sorry

end MathlibGap
