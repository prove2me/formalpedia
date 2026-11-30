-- Prove2me | Theorems.hex_e7.hex_74.Thm_PositivityTheory_ThKEnd_Two_nonarch_of_isInducing
-- name    : PositivityTheory.ThKEnd.Two.nonarch_of_isInducing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:25:28.397143+00:00
-- url     : https://prove2.me/theorems/e77409a6-a74d-546f-95c2-9a5fdf58870f
-- title:
--   Two: nonarch of is Inducing
-- statement:
--   The Two construction uses the nonarch of is Inducing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L16-L23

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups

theorem PositivityTheory.ThKEnd.Two.nonarch_of_isInducing {G S : Type} [AddGroup G] [TopologicalSpace G] [NonarchimedeanAddGroup G]
    [AddGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S] (f : S →+ G) (hf : Topology.IsInducing f) :
    NonarchimedeanAddGroup S := by sorry
