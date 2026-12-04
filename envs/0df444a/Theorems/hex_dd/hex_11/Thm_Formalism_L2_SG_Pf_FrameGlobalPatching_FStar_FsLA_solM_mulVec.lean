-- Prove2me | Theorems.hex_dd.hex_11.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_solM_mulVec
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.solM_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:49:49.026733+00:00
-- url     : https://prove2.me/theorems/dd11856d-b831-5c2e-84f0-01afb4b03290
-- title:
--   Fs LA: sol M mul Vec
-- statement:
--   The Fs LA construction uses the sol M mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L121-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L121-L128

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

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.solM_mulVec {n : Type*} [Fintype n] (H : Matrix n n E) (k ℓ : n → E) (hk : star k ⬝ᵥ (H *ᵥ k) = 0)
    (hℓ : star ℓ ⬝ᵥ k = 1) : solM H k ℓ *ᵥ k = 0 := by sorry
