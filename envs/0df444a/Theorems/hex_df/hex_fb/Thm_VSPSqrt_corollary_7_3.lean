-- Prove2me | Theorems.hex_df.hex_fb.Thm_VSPSqrt_corollary_7_3
-- name    : VSPSqrt.corollary_7_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:44:24.426861+00:00
-- url     : https://prove2.me/theorems/dffb040c-f586-5d2f-a59a-b3102c569362
-- title:
--   Corollary 7.3 — Frobenius bound for Wick tensors
-- statement:
--   Under the setting of Proposition 7.1, for every $r\ge1$,
--   $$\|M_r(\varphi)\|_F\le R^r\,r^{r/2}\,\Sigma_r^{r/4},\qquad\Sigma_r=\sigma+2r^2+r .$$
--
--   This is stronger than the one-block case of Corollary 7.2, and gives the Hilbert–Schmidt term in Proposition 7.5.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 7, Corollary 7.3, p. 22

import Mathlib
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem corollary_7_3 (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hφ : IsBulkDensity N φ σ) (r : ℕ) (hr : 1 ≤ r) :
    hsNorm (wick N r φ : Tensor ℂ r (fun _ => N)) ≤
      Rconst ^ r * (r : ℝ) ^ ((r : ℝ) / 2) * (σ + 2 * (r : ℝ) ^ 2 + r) ^ ((r : ℝ) / 4) := by sorry
end VSPSqrt
