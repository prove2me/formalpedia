-- Prove2me | Theorems.hex_f3.hex_74.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf
-- name    : P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:27:13.726066+00:00
-- url     : https://prove2.me/theorems/f374c2ee-817d-5309-9680-28ed117d00db
-- title:
--   P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  holds ae1f4c9f2bdf: P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  holds ae1f4c9f2bdf
-- statement:
--   The P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  holds ae1f4c9f2bdf construction uses the P2 M Formalism L2 SG Pf Frame Global Patching FStar bwd Term  holds ae1f4c9f2bdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BwdTermHolds.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/BwdTermHolds.lean#L14-L14

import Mathlib
import Definitions.hex_c1.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermOfGx
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Definitions.hex_a2.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BwdTermHolds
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
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (u u' : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS (Formalism.L2.SG.CntLocal.Tn u))
  (what₂ : Finset (Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V))

theorem P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf : BwdTerm' Zd u u' F0 what₂ := by sorry

alias «Formalism».«L2».«SG».«Pf».«FrameGlobalPatching».«FStar».«bwdTerm'_holds» := P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_bwdTerm__holds_ae1f4c9f2bdf
