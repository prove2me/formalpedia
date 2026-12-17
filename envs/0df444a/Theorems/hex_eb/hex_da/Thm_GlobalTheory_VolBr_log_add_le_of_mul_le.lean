-- Prove2me | Theorems.hex_eb.hex_da.Thm_GlobalTheory_VolBr_log_add_le_of_mul_le
-- name    : GlobalTheory.VolBr.log_add_le_of_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:04:30.426265+00:00
-- url     : https://prove2.me/theorems/ebda2e89-6ac7-55bb-84f7-9d01c54beff0
-- title:
--   Vol Br: log add le of mul le
-- statement:
--   The Vol Br construction uses the log add le of mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountContinuousFromAbove.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountContinuousFromAbove.lean#L20-L34

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_94.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogNcardSeminormBallExpSmallLeStatement
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBallsStatement
import Definitions.hex_f1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountNearPowersLeStatement
import Definitions.hex_af.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairBallsFiniteStatement
import Definitions.hex_7c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithSmallSectionsEncardMulLeFiniteLevelStatement
import Definitions.hex_19.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSmallSectionBallOfMulPowSectionStatement
import Definitions.hex_d4.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountLePowGoodPairStatement
import Definitions.hex_7f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountContinuousFromAbove
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
open GlobalTheory GlobalTheory.VolBr

theorem GlobalTheory.VolBr.log_add_le_of_mul_le (a b c d e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a * b ≤ c * d) (hce : c ≤ e) :
    Real.log a + Real.log b ≤ Real.log e + Real.log d := by sorry
