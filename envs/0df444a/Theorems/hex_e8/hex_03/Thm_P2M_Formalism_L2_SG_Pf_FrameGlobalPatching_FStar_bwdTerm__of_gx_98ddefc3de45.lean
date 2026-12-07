-- Prove2me | Theorems.hex_e8.hex_03.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of_gx_98ddefc3de45
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of_gx_98ddefc3de45
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:24.656961+00:00
-- url     : https://prove2.me/theorems/e8038630-834e-5544-bb68-ede415c3d659
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of gx 98ddefc3de45: P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of gx 98ddefc3de45
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of gx 98ddefc3de45 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  of gx 98ddefc3de45 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BwdTermOfGx.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BwdTermOfGx.lean#L14-L15

import Mathlib
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_05.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LastCoordMem
import Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermOfGx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.TermLoc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
variable {D : Formalism.BasicNotions.D7} {Zd : LocDat D} {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u)}
  {what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V)}

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of_gx_98ddefc3de45 (hGX : GenXiRev Zd u' F0) : BwdTerm' Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«bwdTerm'_of_gx» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__of_gx_98ddefc3de45
