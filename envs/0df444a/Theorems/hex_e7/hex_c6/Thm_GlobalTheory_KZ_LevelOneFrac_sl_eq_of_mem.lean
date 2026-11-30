-- Prove2me | Theorems.hex_e7.hex_c6.Thm_GlobalTheory_KZ_LevelOneFrac_sl_eq_of_mem
-- name    : GlobalTheory.KZ.LevelOneFrac.sl_eq_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:48.744134+00:00
-- url     : https://prove2.me/theorems/e7c6d5b4-b901-5e94-afd6-7cb7402e025c
-- title:
--   Level One Frac: sl eq of mem
-- statement:
--   The Level One Frac construction uses the sl eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L155-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerMemAdjoinJOfSlTwoIntInvariant.lean#L155-L161

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.LevelOneFrac.sl_eq_of_mem (X : Tower Ω ε) {r : X.K} (hr : r ∈ Algebra.adjoin Ω {X.jK}) (γ : SL(2, ℤ)) :
    X.sl (ofSL γ) r = r := by sorry
