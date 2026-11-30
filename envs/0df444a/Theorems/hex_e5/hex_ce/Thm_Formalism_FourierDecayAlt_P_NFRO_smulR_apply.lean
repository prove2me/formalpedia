-- Prove2me | Theorems.hex_e5.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFRO_smulR_apply
-- name    : Formalism.FourierDecayAlt.P.NFRO.smulR_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:47:08.933683+00:00
-- url     : https://prove2.me/theorems/e5ce448e-4d19-5a10-b9dc-4552a29fe02c
-- title:
--   NFRO: smul R apply
-- statement:
--   The NFRO construction uses the smul R apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmulRApply.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SmulRApply.lean#L78-L82

import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Definitions.hex_99.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmulRApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter
open scoped ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFRO
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.NFx4
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Formalism.FourierDecayAlt.P.NFRO.smulR_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (c : X →L[ℝ] ℂ) (e : E) (v : X) : smulR c e v = c v • e := by sorry
