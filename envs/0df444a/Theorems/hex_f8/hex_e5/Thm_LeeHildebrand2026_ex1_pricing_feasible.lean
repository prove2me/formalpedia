-- Prove2me | Theorems.hex_f8.hex_e5.Thm_LeeHildebrand2026_ex1_pricing_feasible
-- name    : LeeHildebrand2026.ex1_pricing_feasible
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:32.87206+00:00
-- url     : https://prove2.me/theorems/f8e51ce1-387e-504d-9b3c-7a35c2f656aa
-- title:
--   Example 1: both pricing problems are feasible at the final sample
-- statement:
--   At S = {t2, t3} x {t2, t3}, PR^1(S) is feasible (t1 with the point mass on t1) and PR^2(S) is feasible (t1 with the belief 1/2 t1 + 1/2 t3).
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 4, discussion after Definition def:pricing

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem ex1_pricing_feasible :
    PricingFeasible ex1A {2, 3} ∧ PricingFeasible (fun j i => ex1B i j) {2, 3} := by sorry

end LeeHildebrand2026
