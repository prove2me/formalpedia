-- Prove2me | Theorems.hex_e7.hex_37.Thm_GlobalTheory_CompanionTheory_PartialZeta_infiniteWeight_eq_zero
-- name    : GlobalTheory.CompanionTheory.PartialZeta.infiniteWeight_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:55:56.952067+00:00
-- url     : https://prove2.me/theorems/e73728c6-83bc-5a65-b495-aa6285de4d4f
-- title:
--   Partial Zeta: infinite Weight eq zero
-- statement:
--   The Partial Zeta construction uses the infinite Weight eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootNumberEqDifferentCoeff.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootNumberEqDifferentCoeff.lean#L37-L43

import Mathlib
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_26.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootNumberEqDifferentCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped nonZeroDivisors NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PartialZeta
noncomputable section
variable {F : Type} [Field F] [NumberField F] {χ : HeckeCharacter F}

theorem GlobalTheory.CompanionTheory.PartialZeta.infiniteWeight_eq_zero (h : standardOpenSubgroup F ≤ χ.toIdele.ker)
    (w : InfinitePlace F) : χ.infiniteWeight w = 0 := by sorry
