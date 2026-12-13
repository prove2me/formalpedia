-- Prove2me | Theorems.hex_f3.hex_d1.Thm_ElliottHalberstam_pairSum_le
-- name    : ElliottHalberstam.pairSum_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:31:06.152468+00:00
-- url     : https://prove2.me/theorems/f3d1655d-e209-5509-87bf-4224567ad290
-- title:
--   The divisor sum over pairs of k-th powers up to X is ≤ 4x(2 + log x)²
-- statement:
--   Let $2 \le k \le \lfloor \log_2 X \rfloor$ and let $x$ be real with $X \le x$. With $R = \lfloor X^{1/k} \rfloor$,
--   $$\sum_{1 \le m, m' \le R} d\big(m'^k \dot- m^k\big) \le 4x\,(2 + \log x)^2,$$
--   where $d$ is the divisor function and $\dot-$ is truncated subtraction.
--
--   _Role:_ the uniform pair-sum bound fed into the pair-counting lemma for proper prime powers.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L129-L187

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.pairSum_le {k X : ℕ} (hk : 2 ≤ k) (hkL : k ≤ Nat.log 2 X) {x : ℝ} (hx : (X : ℝ) ≤ x) :
    ((∑ p ∈ Icc 1 (kroot k X) ×ˢ Icc 1 (kroot k X), #(p.2 ^ k - p.1 ^ k).divisors : ℕ) : ℝ) ≤
      4 * x * (2 + Real.log x) ^ 2 := by sorry
