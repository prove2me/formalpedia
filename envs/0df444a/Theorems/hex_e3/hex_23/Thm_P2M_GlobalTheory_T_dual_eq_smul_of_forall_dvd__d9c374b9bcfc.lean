-- Prove2me | Theorems.hex_e3.hex_23.Thm_P2M_GlobalTheory_T_dual_eq_smul_of_forall_dvd__d9c374b9bcfc
-- name    : P2M_GlobalTheory_T_dual_eq_smul_of_forall_dvd__d9c374b9bcfc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:26.948326+00:00
-- url     : https://prove2.me/theorems/e32388a8-8f4e-5e4c-9870-69c4777f2426
-- title:
--   P2 M Global Theory T dual eq smul of forall dvd  d9c374b9bcfc: P2 M Global Theory T dual eq smul of forall dvd  d9c374b9bcfc
-- statement:
--   The P2 M Global Theory T dual eq smul of forall dvd  d9c374b9bcfc construction uses the P2 M Global Theory T dual eq smul of forall dvd  d9c374b9bcfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEqSmulOfForallDvdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEqSmulOfForallDvdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvd
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_38.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_dual_eq_smul_of_forall_dvd__d9c374b9bcfc : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O), (∀ x : O, a * x = 0 → x = 0) → ∀ l : Module.Dual O M, (∀ w, a ∣ l w) → ∃ l' : Module.Dual O M, l = a • l' := by sorry

alias «GlobalTheory».«T».«dual_eq_smul_of_forall_dvd'» := P2M_GlobalTheory_T_dual_eq_smul_of_forall_dvd__d9c374b9bcfc
