-- Prove2me | Theorems.hex_f3.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Num_QuotModel_euler_order
-- name    : GlobalTheory.CompanionTheory.Ar.Num.QuotModel.euler_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:49:23.073137+00:00
-- url     : https://prove2.me/theorems/f398d53f-c44c-5b23-8a8b-98d47c3918bf
-- title:
--   Quot Model: euler order
-- statement:
--   The Quot Model construction uses the euler order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L375-L380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/IsLatFamilyLineFamZero.lean#L375-L380

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
open Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Num.QuotModel.euler_order :
    TrivFlagMod ℤ 2 (pt genT) 2 ![fun _ => -1, fun _ => 1] ∧
    ¬ TrivFlagMod ℤ 2 (pt genT) 2 ![fun _ => 1, fun _ => -1] := by sorry
