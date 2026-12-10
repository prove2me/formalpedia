-- Prove2me | Theorems.hex_fd.hex_5c.Thm_GlobalTheory_ExpTie_atPts_h_lt_g
-- name    : GlobalTheory.ExpTie.atPts_h_lt_g
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:09:23.273957+00:00
-- url     : https://prove2.me/theorems/fd5c3694-1f9a-570d-843e-bb8e39f0f54b
-- title:
--   Exp Tie: at Pts h lt g
-- statement:
--   The Exp Tie construction uses the at Pts h lt g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterHeightLtGenus.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParameterHeightLtGenus.lean#L65-L68

import Mathlib
import Definitions.hex_f3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPtsImp
import Definitions.hex_51.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterHeightLtGenus
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
open GlobalTheory GlobalTheory.ExpTie

theorem GlobalTheory.ExpTie.atPts_h_lt_g : AtPts fun Fm x _ i _ =>
    ∀ (j : Fin (Fm.D x i).R.m) a, (GlobalTheory.ExpTie.parOf (Fm.L x i) j).h < ((Fm.D x i).host.g a : ℝ) := by sorry
