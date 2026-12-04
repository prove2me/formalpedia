-- Prove2me | Theorems.hex_ff.hex_17.Thm_Formalism_L2_SG_Pf_BDat_locOk_locB
-- name    : Formalism.L2.SG.Pf.BDat.locOk_locB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:40:22.104259+00:00
-- url     : https://prove2.me/theorems/ff1781ab-9456-52aa-b7be-c8c3f6589f3a
-- title:
--   BDat: loc Ok loc B
-- statement:
--   The BDat construction uses the loc Ok loc B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BDataOf.lean#L58-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BDataOf.lean#L58-L82

import Mathlib
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_39.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesSh
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_6b.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqCut
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB
open scoped ENNReal
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BDat
variable (D : D7)

theorem Formalism.L2.SG.Pf.BDat.locOk_locB {Ch Cg b : ℝ} (τ : D.what₂.Tau) (w w' : D.what₂.Word) (θ : ℝ) (W : LocW D.R.k D.R.rS)
    (A : LocS W) (hW : GoodW D τ w w' θ W) (hA : GoodS D (lamD D τ) A) (hT : 0 < Tr D w) (hT' : 0 < Tr D w')
    (hka : 0 < Formalism.MainNotions.S.Bridge.kaS D) (hv : 0 < D.host.v) (hθ : 0 < θ)
    (hS : StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) (lamD D τ) (uS D w τ) (uS D w' τ) (Tr D w) (Tr D w')
      (Formalism.MainNotions.S.Bridge.kaS D) b)
    (hF : 1 ≤ Tr D w * Formalism.MainNotions.S.Bridge.kaS D ^ (2 * D.R.rS))
    (hF' : 1 ≤ Tr D w' * Formalism.MainNotions.S.Bridge.kaS D ^ (2 * D.R.rS)) :
    LocOk D Ch Cg (locB D τ w w' θ W (lamD D τ) A hW hA hT hT') (lamSH D.R (D.hc τ)) (kaRe D) b (kaRe D) := by sorry
