-- Prove2me | Theorems.hex_e2.hex_57.Thm_GlobalTheory_FockTransl_integrable_exp_lin_sub_sq_norm_complex
-- name    : GlobalTheory.FockTransl.integrable_exp_lin_sub_sq_norm_complex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:30:59.889619+00:00
-- url     : https://prove2.me/theorems/e25781b8-0066-5991-9cd4-0a1fb5dcbc2c
-- title:
--   Fock Transl: integrable exp lin sub sq norm complex
-- statement:
--   The Fock Transl construction uses the integrable exp lin sub sq norm complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableGaussianExpLinearNormTermComplexMatrix.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableGaussianExpLinearNormTermComplexMatrix.lean#L13-L29

import Mathlib
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_cc.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableGaussianExpLinearNormTermComplexMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
noncomputable section
open GlobalTheory GlobalTheory.FockTransl

theorem GlobalTheory.FockTransl.integrable_exp_lin_sub_sq_norm_complex {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    Integrable fun w : ℂ => Real.exp (r * ‖w‖ - c * ‖w‖ ^ 2 / 2) := by sorry
