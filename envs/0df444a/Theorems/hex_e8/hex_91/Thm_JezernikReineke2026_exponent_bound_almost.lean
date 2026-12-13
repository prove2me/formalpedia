-- Prove2me | Theorems.hex_e8.hex_91.Thm_JezernikReineke2026_exponent_bound_almost
-- name    : JezernikReineke2026.exponent_bound_almost
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:57:47.655054+00:00
-- url     : https://prove2.me/theorems/e891b2ba-7ccb-509c-bbeb-f6f765197161
-- title:
--   Theorem 3.3 proof: the exponent is at most -c n
-- statement:
--   For k >= 2 and 0 < eta there is c > 0 such that E(d, d + r) <= -c n whenever 1 <= d, 2d <= n and r < (eps_opt - eta) d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.2, proof of Theorem 3.3 and its footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem exponent_bound_almost (k : ℕ) (hk : 2 ≤ k) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ n d r : ℕ, 1 ≤ d → 2 * d ≤ n → (r : ℝ) < (epsOpt k - η) * d →
      Eform k n d (d + r) ≤ -c * n := by
  sorry

end JezernikReineke2026
