-- Prove2me | Theorems.hex_f1.hex_c0.Thm_GlobalTheory_KZ_UnRoot_exists_comap_eq
-- name    : GlobalTheory.KZ.UnRoot.exists_comap_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:32:35.564299+00:00
-- url     : https://prove2.me/theorems/f1c06112-f7e7-57e3-a92f-6cac8855bd8f
-- title:
--   Un Root: exists comap eq
-- statement:
--   The Un Root construction uses the exists comap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemModularUnitsOfRootMemKummerAdjoin.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemModularUnitsOfRootMemKummerAdjoin.lean#L12-L37

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_6b.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfPowEqOne
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularUnitsOfRootMemKummerAdjoin
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.UnRoot

theorem GlobalTheory.KZ.UnRoot.exists_comap_eq {K L : Type} [Field K] [Field L] (f : K →+* L) (U : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = U := by sorry
