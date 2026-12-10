-- Prove2me | Theorems.hex_ea.hex_a1.Thm_GlobalTheory_PDivGroup_finite_omega_of_natCast_eq_zero
-- name    : GlobalTheory.PDivGroup.finite_omega_of_natCast_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:12:29.088342+00:00
-- url     : https://prove2.me/theorems/eaa1fd90-88cb-5f7c-8102-66a7121fc80b
-- title:
--   PDiv Group: finite omega of nat Cast eq zero
-- statement:
--   The PDiv Group construction uses the finite omega of nat Cast eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DieudonneModulesFreeFinite.lean#L36-L38

import Mathlib
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_e8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFinite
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
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.PDivGroup
variable {p : ℕ} {R : Type} [CommRing R]

theorem GlobalTheory.PDivGroup.finite_omega_of_natCast_eq_zero (G : PDivGroup p R) (hp : (p : R) = 0) :
    Module.Finite R G.omega := by sorry
