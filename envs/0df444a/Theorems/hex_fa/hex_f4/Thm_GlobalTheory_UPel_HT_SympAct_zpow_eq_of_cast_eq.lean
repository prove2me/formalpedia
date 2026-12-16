-- Prove2me | Theorems.hex_fa.hex_f4.Thm_GlobalTheory_UPel_HT_SympAct_zpow_eq_of_cast_eq
-- name    : GlobalTheory.UPel.HT.SympAct.zpow_eq_of_cast_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T23:01:03.197258+00:00
-- url     : https://prove2.me/theorems/faf4252a-7ffc-57f5-a0bb-29cb8068f71c
-- title:
--   Symp Act: zpow eq of cast eq
-- statement:
--   The Symp Act construction uses the zpow eq of cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticSimilitudeActionOnLevelFamily.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticSimilitudeActionOnLevelFamily.lean#L48-L52

import Mathlib
import Definitions.hex_93.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorSymplecticLevelFamilyUniversalProper
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_72.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCycAwayHomComplex
import Definitions.hex_6f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectLoweredLevel
import Definitions.hex_45.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompBis
import Definitions.hex_01.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticSimilitudeActionOnLevelFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.SympAct

theorem GlobalTheory.UPel.HT.SympAct.zpow_eq_of_cast_eq {G : Type*} [Group G] {M : ℕ} (z : G) (hz : z ^ M = 1) {k l : ℤ}
    (hkl : (k : ZMod M) = l) : z ^ k = z ^ l := by sorry
