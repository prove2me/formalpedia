-- Prove2me | Theorems.hex_eb.hex_4f.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_om_combine__ca0f0bb6b391
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_om_combine__ca0f0bb6b391
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:18:23.670974+00:00
-- url     : https://prove2.me/theorems/eb4f5732-edbb-59c3-9167-4119b3d69ac9
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc om combine  ca0f0bb6b391: P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc om combine  ca0f0bb6b391
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc om combine  ca0f0bb6b391 construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar Fs Loc om combine  ca0f0bb6b391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarIdentPf.lean#L80-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarIdentPf.lean#L80-L88

import Mathlib
import Definitions.hex_d7.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGlob
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_f1.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfE
import Definitions.hex_03.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarIdentPf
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLoc
variable {D : D7} (Zd : LocDat D) (p : PlF D)

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_om_combine__ca0f0bb6b391 (f g1 g2 : Fin (D.R.rS + 1) → (VS D).V) (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (P K : (D.s.atP p).Ep) :
    (Zd.M p).L.cj (P * (D.s.atP p).ιE (GDl f g2 (D.R.rS + 1))) • (K • baseChange₂ D p (β (Gom f g1))) -
      (Zd.M p).L.cj (P * (D.s.atP p).ιE (GDl f g1 (D.R.rS + 1))) • (K • baseChange₂ D p (Gom f g2)) =
    ((Zd.M p).L.cj P * K) • baseChange₂ D p (star (GDl f g2 (D.R.rS + 1)) • β (Gom f g1) -
      star (GDl f g1 (D.R.rS + 1)) • Gom f g2) := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«FsLoc».«om_combine'» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLoc_om_combine__ca0f0bb6b391
