-- Prove2me | Theorems.hex_f6.hex_28.Thm_Formalism_MainNotions_PairMembershipBlocks_restMEM_of_last
-- name    : Formalism.MainNotions.PairMembershipBlocks.restMEM_of_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:20:20.152666+00:00
-- url     : https://prove2.me/theorems/f6285967-58c7-52ed-8ddf-6f538a4c1f72
-- title:
--   Pair Membership Blocks: rest MEM of last
-- statement:
--   The Pair Membership Blocks construction uses the rest MEM of last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients.lean#L34-L40

import Definitions.hex_c9.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
import Definitions.hex_8e.hex_b7.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WBound
import Definitions.hex_d7.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestOneOpOf
import Definitions.hex_f7.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DoubleMonomialApply
import Definitions.hex_20.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_XXgZeroP
import Definitions.hex_ff.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_GeoTouch
import Definitions.hex_04.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RenameMemSupported
import Definitions.hex_36.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_CompDEqHomComp
import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
import Definitions.hex_55.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PmatDetMem
import Definitions.hex_cb.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_FortyEightBoundArith
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Definitions.hex_8a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SupportedOfSupport
import Definitions.hex_57.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_SumFiberMultideg
import Definitions.hex_e4.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MemTSetIff
import Definitions.hex_2d.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_MultidegSingle
import Definitions.hex_91.hex_2c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_Lam1SPderivAndXMulLeAddIndicator
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Definitions.hex_2f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem Formalism.MainNotions.PairMembershipBlocks.restMEM_of_last (hNO : NoOpStep) (hPl : RestPl)
    (hAr : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ C : ℝ, C₁ ≤ C → ∀ CLa : ℝ, RestArithStep C CLa)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestMEM D CLa Ck Crk Cdeg := by sorry
