-- Prove2me | Theorems.hex_f2.hex_41.Thm_YM185_symanzik_o4_unique_weights
-- name    : YM185.symanzik_o4_unique_weights
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:46:19.239209+00:00
-- url     : https://prove2.me/theorems/f2418fb3-94af-59d1-82da-0fd7874f3962
-- title:
--   Symanzik o4 unique weights: Theorem 1 (Exact O(a^4) Continuum Symanzik Weight Uniqueness on 4D D_4):
-- statement:
--   Theorem 1 (Exact O(a^4) Continuum Symanzik Weight Uniqueness on 4D D_4):
--     Writing w_tri = pt / q and w_sq = -ns / q (pt, ns, q : Nat):
--       O(k^2) normalization:  4*pt = 4*q + 12*ns
--       O(k^4) cancellation:   2*pt = 12*ns
--     uniquely forces pt = 2*q and 3*ns = q (i.e. w_tri = 2, w_sq = -1/3), together with
--     the exact continuum identities 2*4 - (1/3)*12 = 4 and 2*(2/9) - (1/3)*(4/3) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM185.symanzik_o4_unique_weights` from `src/lean/Core.lean` (`ARR-2026-7GGS5D5S809VDV91`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Ghost-Free O(a^4) Symanzik-Improved Square-Plaquette Yang-Mills Theory on Four-Dimensional D_4: Octahedral Walsh-Hadamard Sum-of-Squares Dominance, Cubic Zero-C", AIRR.SCIENCE record ARR-2026-7GGS5D5S809VDV91, https://airr.science/papers/ARR-2026-7GGS5D5S809VDV91/ — src/lean/Core.lean#L136-L162

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem YM185.symanzik_o4_unique_weights
    (pt ns q : Nat)
    (h_norm : 4 * pt = 4 * q + 12 * ns)
    (h_o4   : 2 * pt = 12 * ns) :
    pt = 2 * q ∧ 3 * ns = q ∧
    (2 * 4 * 3 = 4 * 3 + 12) ∧ (2 * 2 * 3 = 12) := by sorry
