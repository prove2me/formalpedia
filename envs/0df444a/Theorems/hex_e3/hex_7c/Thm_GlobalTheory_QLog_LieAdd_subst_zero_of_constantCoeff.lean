-- Prove2me | Theorems.hex_e3.hex_7c.Thm_GlobalTheory_QLog_LieAdd_subst_zero_of_constantCoeff
-- name    : GlobalTheory.QLog.LieAdd.subst_zero_of_constantCoeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:50.444283+00:00
-- url     : https://prove2.me/theorems/e37cc964-b479-56b0-8d6b-ac95e9c9e8f2
-- title:
--   Lie Add: subst zero of constant Coeff
-- statement:
--   The Lie Add construction uses the subst zero of constant Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L14-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L14-L28

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.LieAdd
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.QLog.LieAdd.subst_zero_of_constantCoeff {f : MvPowerSeries (Fin d) R} (hf : constantCoeff f = 0) :
    subst (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R)) f = 0 := by sorry
