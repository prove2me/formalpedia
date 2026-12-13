-- Prove2me | Theorems.hex_f8.hex_c0.Thm_ElliottHalberstam_LFunction_eq_zero_of_charProd_eq_one
-- name    : ElliottHalberstam.LFunction_eq_zero_of_charProd_eq_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:38.281544+00:00
-- url     : https://prove2.me/theorems/f8c0b704-f3ac-5ae9-9cf8-a417be65b0f7
-- title:
--   Characters with principal product share real zeros
-- statement:
--   Let $\chi_1, \chi_2$ be non-principal Dirichlet characters modulo $q_1, q_2$ with $\chi_1^2 = 1$, and suppose their product $\chi_1\chi_2$ modulo $q_1q_2$ (`charProd`) is principal. If $\beta > 0$ and $L(\beta, \chi_1) = 0$, then
--   $$L(\beta, \chi_2) = 0.$$
--
--   _Role:_ handles the degenerate case in the proof of Siegel's theorem where $\chi_1\chi_2$ is principal.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L192-L229

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.LFunction_eq_zero_of_charProd_eq_one {q1 q2 : ℕ} [NeZero q1] [NeZero q2]
    {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2} (hχ1 : χ1 ≠ 1)
    (hχ1sq : χ1 ^ 2 = 1) (hχ2 : χ2 ≠ 1) (h : charProd χ1 χ2 = 1) {β : ℝ} (hβ : 0 < β)
    (hz : LFunction χ1 β = 0) : LFunction χ2 β = 0 := by sorry
