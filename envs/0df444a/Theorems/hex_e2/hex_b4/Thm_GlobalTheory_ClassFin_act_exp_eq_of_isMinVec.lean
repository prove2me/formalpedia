-- Prove2me | Theorems.hex_e2.hex_b4.Thm_GlobalTheory_ClassFin_act_exp_eq_of_isMinVec
-- name    : GlobalTheory.ClassFin.act_exp_eq_of_isMinVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:56:48.976173+00:00
-- url     : https://prove2.me/theorems/e2b466d5-208e-4087-a2a9-49f4c6d93849
-- title:
--   Class Fin: act exp eq of is Min Vec
-- statement:
--   The Class Fin construction uses the act exp eq of is Min Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorActionHermitianExpFixedOfMinNorm.lean#L14-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TensorActionHermitianExpFixedOfMinNorm.lean#L14-L94

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorPowerSumRightActionNormAndContinuity
import Definitions.hex_d5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TensorActionHermitianExpFixedOfMinNorm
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
open GlobalTheory GlobalTheory.ClassFin
open Matrix
open scoped Kronecker ComplexOrder TensorProduct

theorem GlobalTheory.ClassFin.act_exp_eq_of_isMinVec : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (d : Fin m → ℕ) (v : _root_.GlobalTheory.ClassFin.TIdx ι d → ℂ) (U : Matrix ι ι ℂ) (δ : ι → ℝ), _root_.GlobalTheory.ClassFin.IsMinVec d v → U * Uᴴ = 1 → ∑ i, δ i = 0 → _root_.GlobalTheory.ClassFin.nsq (_root_.GlobalTheory.ClassFin.act d v (U * diagonal (fun i => (Real.exp (δ i) : ℂ)) * Uᴴ)) = _root_.GlobalTheory.ClassFin.nsq v → ∀ s : ℝ, _root_.GlobalTheory.ClassFin.act d v (U * diagonal (fun i => (Real.exp (s * δ i) : ℂ)) * Uᴴ) = v := by sorry
