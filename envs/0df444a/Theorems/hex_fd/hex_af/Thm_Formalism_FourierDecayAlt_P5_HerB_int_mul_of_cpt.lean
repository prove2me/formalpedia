-- Prove2me | Theorems.hex_fd.hex_af.Thm_Formalism_FourierDecayAlt_P5_HerB_int_mul_of_cpt
-- name    : Formalism.FourierDecayAlt.P5.HerB.int_mul_of_cpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:04:05.404057+00:00
-- url     : https://prove2.me/theorems/fdaf32b7-9e15-5c5d-b75c-ca59fe6dc0c1
-- title:
--   Her B: int mul of cpt
-- statement:
--   The Her B construction uses the int mul of cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntMulOfCpt.lean#L63-L68

import Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

theorem Formalism.FourierDecayAlt.P5.HerB.int_mul_of_cpt {a b : ℂ → ℂ} (ha : Continuous a) (hac : HasCompactSupport a)
    (hU : tsupport a ⊆ {c | c ≠ 0}) (hb : ContinuousOn b {c | c ≠ 0}) : Integrable (fun x => a x * b x) := by sorry
