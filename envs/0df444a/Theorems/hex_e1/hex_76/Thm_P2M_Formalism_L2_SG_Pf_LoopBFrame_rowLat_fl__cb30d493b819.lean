-- Prove2me | Theorems.hex_e1.hex_76.Thm_P2M_Formalism_L2_SG_Pf_LoopBFrame_rowLat_fl__cb30d493b819
-- name    : P2M_Formalism_L2_SG_Pf_LoopBFrame_rowLat_fl__cb30d493b819
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:07:58.876633+00:00
-- url     : https://prove2.me/theorems/e17605e1-4f2a-5f3d-b619-cc4f1216351d
-- title:
--   P2 M Formalism L2 SG Pf Loop BFrame row Lat fl  cb30d493b819: P2 M Formalism L2 SG Pf Loop BFrame row Lat fl  cb30d493b819
-- statement:
--   The P2 M Formalism L2 SG Pf Loop BFrame row Lat fl  cb30d493b819 construction uses the P2 M Formalism L2 SG Pf Loop BFrame row Lat fl  cb30d493b819 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopBFrame.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LoopBFrame.lean#L18-L23

import Mathlib
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WittFlags
import Definitions.hex_be.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FrameOpFull
import Definitions.hex_fe.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBFrame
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopsFinal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBFrame
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} (W : WittDat X) (hI : SIso D.s (sOf hF))

theorem P2M_Formalism_L2_SG_Pf_LoopBFrame_rowLat_fl__cb30d493b819 {u u' : D.what₂.Word} (t : D.s.Term u u') :
    IsRowLat D (fl'Of W hI t).fl (lamOf W hI t) := by sorry

alias «Formalism».«L2».«SG».«Pf».«LoopBFrame».«rowLat_fl'» := P2M_Formalism_L2_SG_Pf_LoopBFrame_rowLat_fl__cb30d493b819
