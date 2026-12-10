-- Prove2me | Theorems.hex_eb.hex_38.Thm_GlobalTheory_Poinc_SumSqFunctional_quadR_eq
-- name    : GlobalTheory.Poinc.SumSqFunctional.quadR_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T15:21:10.002525+00:00
-- url     : https://prove2.me/theorems/eb38de7b-fa59-5887-a8c5-8c9ae0f2f5b7
-- title:
--   Sum Sq Functional: quad R eq
-- statement:
--   The Sum Sq Functional construction uses the quad R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FunctionalPosOnSquaresEqSumOfSquares.lean#L13-L15

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_be.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulEqSumVecMulVecSpanningFamily
import Definitions.hex_2f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionalPosOnSquaresEqSumOfSquares
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.SumSqFunctional
open Matrix

theorem GlobalTheory.Poinc.SumSqFunctional.quadR_eq {r : ℕ} (L : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℝ) :
    star v ⬝ᵥ (L.map (Int.cast : ℤ → ℝ)) *ᵥ v = quadR L v := by sorry
