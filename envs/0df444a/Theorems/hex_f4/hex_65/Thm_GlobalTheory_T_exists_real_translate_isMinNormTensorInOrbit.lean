-- Prove2me | Theorems.hex_f4.hex_65.Thm_GlobalTheory_T_exists_real_translate_isMinNormTensorInOrbit
-- name    : GlobalTheory.T.exists_real_translate_isMinNormTensorInOrbit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:44.141918+00:00
-- url     : https://prove2.me/theorems/f4650c93-940a-4f20-bb36-ca7502059b4a
-- title:
--   T: exists real translate is Min Norm Tensor In Orbit
-- statement:
--   The T construction uses the exists real translate is Min Norm Tensor In Orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRealTranslateIsMinNormTensorInOrbitStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsRealTranslateIsMinNormTensorInOrbitStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbit
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_cb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRealTranslateIsMinNormTensorInOrbitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_real_translate_isMinNormTensorInOrbit : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (t : TIdx ι d → ℝ), (∃ w ∈ orb d (fun k => (t k : ℂ)), IsMinVec d w) → ∃ g : Matrix ι ι ℝ, g.det = 1 ∧ IsMinVec d (act d (fun k => (t k : ℂ)) (g.map (fun r : ℝ => (r : ℂ)))) := by sorry
