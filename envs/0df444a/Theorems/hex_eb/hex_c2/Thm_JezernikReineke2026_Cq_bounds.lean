-- Prove2me | Theorems.hex_eb.hex_c2.Thm_JezernikReineke2026_Cq_bounds
-- name    : JezernikReineke2026.Cq_bounds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:57:36.870074+00:00
-- url     : https://prove2.me/theorems/ebc2f30f-effa-51c8-b93c-36c32b49d2d3
-- title:
--   Section 3.1: two-sided bounds for C_q from a partial product
-- statement:
--   For q >= 2 and m with 1 - q^(-m)/(q - 1) > 0: (prod_{i<=m}(1 - q^(-i)))^(-1) <= C_q <= (prod_{i<=m}(1 - q^(-i)) (1 - q^(-m)/(q - 1)))^(-1).
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.1

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem Cq_bounds (q : ℝ) (hq : 2 ≤ q) (m : ℕ) (hm : 0 < 1 - (q ^ m)⁻¹ / (q - 1)) :
    (∏ i ∈ Finset.range m, (1 - q ^ (-((i : ℤ) + 1))))⁻¹ ≤ Cq q ∧
      Cq q ≤ ((∏ i ∈ Finset.range m, (1 - q ^ (-((i : ℤ) + 1)))) * (1 - (q ^ m)⁻¹ / (q - 1)))⁻¹ := by
  sorry

end JezernikReineke2026
