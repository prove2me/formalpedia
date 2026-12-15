-- Prove2me | Theorems.hex_df.hex_88.Thm_ElliottHalberstam_FriedlanderGranvilleStrongStatement_weak
-- name    : ElliottHalberstam.FriedlanderGranvilleStrongStatement.weak
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:37.747399+00:00
-- url     : https://prove2.me/theorems/df884aff-3e37-55a7-b9de-0b17e0f70bb1
-- title:
--   The strong form implies the weak one (the sum over more moduli is larger)
-- statement:
--   The strong form implies the weak one (the sum over more moduli is larger).
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Endpoint.lean#L169-L183

import Mathlib
import Definitions.hex_c9.hex_52.Def_EH_Endpoint

open Finset Real
open ElliottHalberstam

theorem ElliottHalberstam.FriedlanderGranvilleStrongStatement.weak (h : FriedlanderGranvilleStrongStatement) :
    FriedlanderGranvilleStatement := by sorry
