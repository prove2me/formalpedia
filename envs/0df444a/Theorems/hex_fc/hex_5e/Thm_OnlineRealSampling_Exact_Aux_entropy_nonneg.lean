-- Prove2me | Theorems.hex_fc.hex_5e.Thm_OnlineRealSampling_Exact_Aux_entropy_nonneg
-- name    : OnlineRealSampling.Exact.Aux.entropy_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:54.885961+00:00
-- url     : https://prove2.me/theorems/fc5eb70d-c920-5c8f-87d1-6a757416b9de
-- title:
--   Nonnegativity of the entropy loss
-- statement:
--   For every environment producing valid oracles, every parameter $\epsilon$ and every $n$, the entropy loss of Algorithm 2 satisfies
--
--   $$L_n=\mathbb E\Big[T_n-\sum_{i=1}^n\lg\frac{1}{f_i(X_i)}\Big]\ \ge\ 0.$$
--
--   In fact the centred variable is nonnegative pointwise: the $T_n$ bits read determine the outputs, so $2^{-T_n}\le\prod_i f_i(X_i)$.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 1, definition (3) of entropy loss, and Theorem 1.2

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- The entropy loss of Algorithm 2 is nonnegative (the centred variable is pointwise
nonnegative). -/
theorem entropy_nonneg (w : ℕ) (ε : ℝ) {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    (env : Ξ → List ℕ → CDFOracle) (hv : ∀ ξ h, (env ξ h).Valid) (n : ℕ) :
    0 ≤ entropyLoss w μ ε env n := by sorry
end OnlineRealSampling.Exact.Aux
