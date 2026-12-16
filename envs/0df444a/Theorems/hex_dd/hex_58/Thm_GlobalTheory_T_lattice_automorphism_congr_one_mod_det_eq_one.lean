-- Prove2me | Theorems.hex_dd.hex_58.Thm_GlobalTheory_T_lattice_automorphism_congr_one_mod_det_eq_one
-- name    : GlobalTheory.T.lattice_automorphism_congr_one_mod_det_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:32:46.668057+00:00
-- url     : https://prove2.me/theorems/dd580955-8035-51d7-b1e9-6dbce2b39114
-- title:
--   T: lattice automorphism congr one mod det eq one
-- statement:
--   The T construction uses the lattice automorphism congr one mod det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAutomorphismCongrOneModDetEqOneStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeAutomorphismCongrOneModDetEqOneStatement.lean#L6-L7

import Mathlib
import Definitions.hex_25.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAutomorphismCongrOneModDetEqOne
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_df.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeAutomorphismCongrOneModDetEqOneStatement
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lattice_automorphism_congr_one_mod_det_eq_one : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (k : X ≃+ X) (m : ℕ), 3 ≤ m → (∀ x, CongMod m (k x) x) → LinearMap.det (k.toIntLinearEquiv : X →ₗ[ℤ] X) = 1 := by sorry
