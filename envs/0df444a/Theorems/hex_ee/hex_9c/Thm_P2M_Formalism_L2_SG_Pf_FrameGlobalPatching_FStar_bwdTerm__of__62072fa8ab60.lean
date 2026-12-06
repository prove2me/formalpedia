-- Prove2me | Theorems.hex_ee.hex_9c.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of__62072fa8ab60
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of__62072fa8ab60
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:13:54.715815+00:00
-- url     : https://prove2.me/theorems/ee9c5ab8-128e-591c-bc29-22e84b3b5837
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of  62072fa8ab60: P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of  62072fa8ab60
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of  62072fa8ab60 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of  62072fa8ab60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowLatOfMove.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowLatOfMove.lean#L63-L64

import Mathlib
import Definitions.hex_83.hex_d6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FrameActOne
import Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BwdCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable {Zd}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of__62072fa8ab60 (hOK : BtOK Zd u u' F0 what₂) (hGX : GenXiRev Zd u' F0) : BwdTerm' Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«bwdTerm'_of'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of__62072fa8ab60
