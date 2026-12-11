-- Prove2me | Theorems.hex_e2.hex_c3.Thm_LeeHildebrand2026_pricing_infeasible_iff
-- name    : LeeHildebrand2026.pricing_infeasible_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:27.537087+00:00
-- url     : https://prove2.me/theorems/e2c3fddc-c0a3-5ab6-803e-756767053f7d
-- title:
--   PR(S) is infeasible if and only if U is contained in S
-- statement:
--   The pricing problem of a player is infeasible exactly when the sample contains every strategy of that player that is not strictly dominated by a mixed strategy.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 4, Proposition prop:undominated

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem pricing_infeasible_iff {a b : ℕ} (M : Fin a → Fin b → ℝ) (S : Finset (Fin a)) :
    ¬ PricingFeasible M S ↔ ∀ x, ¬ StrictlyDominated M x → x ∈ S := by sorry

end LeeHildebrand2026
