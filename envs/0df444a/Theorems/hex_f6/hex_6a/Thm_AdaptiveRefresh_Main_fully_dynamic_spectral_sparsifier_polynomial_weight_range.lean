-- Prove2me | Theorems.hex_f6.hex_6a.Thm_AdaptiveRefresh_Main_fully_dynamic_spectral_sparsifier_polynomial_weight_range
-- name    : AdaptiveRefresh.Main.fully_dynamic_spectral_sparsifier_polynomial_weight_range
-- status  : Open
-- author  : @diandian
-- created : 2026-12-12T01:18:31.581827+00:00
-- url     : https://prove2.me/theorems/f66ace06-b4ec-5eb9-8787-ed0d39f9b73f
-- title:
--   Theorem 1.1 — fully dynamic adaptive spectral sparsification
-- statement:
--   Fix the polynomial horizon exponent, the weight exponent r, and a positive failure exponent. The initial graph and every insertion offered by the strategy have weights in the same known interval $[N^{-r},N^r]$, where $N=\max(2,n)$. One finite online program and uniform bounds give joint termination, relative spectral accuracy, output size, initialization work, and amortized update work on the stated high-probability event against each measurable past-randomness-adaptive strategy. Probability uses the continuous uniform tape.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=2

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction MeasureTheory

theorem AdaptiveRefresh.Main.fully_dynamic_spectral_sparsifier_polynomial_weight_range (h r : ℕ)
    (c : ℝ) (hc : 0 < c) :
    ∃ (P : OnlineProgram) (B : ResourceBounds), PositiveBounds B ∧
      ∀ (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy),
        0 < ε → ε < 1 / 2 → ValidGraph n G → G.length ≤ m → WeightBound r n G →
        PolynomialWeightRange r n G → T ≤ (n + m + 2) ^ h → Measurable S →
        (∀ (hist : History) (id u v : ℕ) (w : ℝ),
          S hist = ([0,id,u,v],[w]) →
          (((max 2 n : ℕ) : ℝ) ^ r)⁻¹ ≤ w ∧ w ≤ ((max 2 n : ℕ) : ℝ) ^ r) →
        successLowerBound m c ≤ continuousTapeLaw
          {ω | Successful P B n m r T ε G false S (SpectralApprox n ε) ω} := by sorry
