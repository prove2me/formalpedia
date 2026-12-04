-- Prove2me | Theorems.hex_fb.hex_51.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdPair_of___6c46604a209d
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdPair_of___6c46604a209d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:15:47.207479+00:00
-- url     : https://prove2.me/theorems/fb5152d0-63f1-56d1-83d6-45711de8d2db
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Pair of   6c46604a209d: P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Pair of   6c46604a209d
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Pair of   6c46604a209d construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Pair of   6c46604a209d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBeta.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBwdBeta.lean#L87-L97

import Mathlib
import Definitions.hex_e7.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdPairOfTermBeta
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_f6.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open BwdBetaCut
variable (u u' F0 what₂)
variable {u u' F0 what₂}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdPair_of___6c46604a209d (h2 : BwdTerm' Zd u u' F0 what₂) (h4 : BwdBeta' Zd u u' F0 what₂) : BwdPair Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«bwdPair_of''» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdPair_of___6c46604a209d
