-- Prove2me | Theorems.hex_f2.hex_2f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_gram_add_right
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:50:02.937974+00:00
-- url     : https://prove2.me/theorems/f22f2314-8f21-52e5-86fb-8623de70b2bc
-- title:
--   Fs LA: gram add right
-- statement:
--   The Fs LA construction uses the gram add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarFrameLA.lean#L40-L43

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
variable {S}

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.gram_add_right {m n : Type*} (u : n → S.V) (v₁ v₂ : m → S.V) :
    gram S u (v₁ + v₂) = gram S u v₁ + gram S u v₂ := by sorry
