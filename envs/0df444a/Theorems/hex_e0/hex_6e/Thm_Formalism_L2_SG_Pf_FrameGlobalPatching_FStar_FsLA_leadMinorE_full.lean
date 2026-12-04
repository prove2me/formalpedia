-- Prove2me | Theorems.hex_e0.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_leadMinorE_full
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.leadMinorE_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:50:44.686476+00:00
-- url     : https://prove2.me/theorems/e06e2612-e8b5-587f-844c-74b3526fc405
-- title:
--   Fs LA: lead Minor E full
-- statement:
--   The Fs LA construction uses the lead Minor E full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L67-L71

import Mathlib
import Definitions.hex_90.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarSteps
import Definitions.hex_a9.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrameLA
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.leadMinorE_full {r : ℕ} (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : leadMinorE A (r + 1) = A.det := by sorry
