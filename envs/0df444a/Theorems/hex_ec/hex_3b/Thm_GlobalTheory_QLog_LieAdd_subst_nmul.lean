-- Prove2me | Theorems.hex_ec.hex_3b.Thm_GlobalTheory_QLog_LieAdd_subst_nmul
-- name    : GlobalTheory.QLog.LieAdd.subst_nmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:47.810488+00:00
-- url     : https://prove2.me/theorems/ec3bafbc-34be-5a2a-857d-63beeb0f55fb
-- title:
--   Lie Add: subst nmul
-- statement:
--   The Lie Add construction uses the subst nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L41-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentEqZeroOfFormalGroupLawCoboundaryOneEqZero.lean#L41-L66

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

theorem GlobalTheory.QLog.LieAdd.subst_nmul {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R}
    (hμ : ∀ i, constantCoeff (μ i) = 0) {f : MvPowerSeries (Fin d) R} (hf0 : constantCoeff f = 0)
    (hf : cob1 μ f = 0) (n : ℕ) : subst (nmul μ n) f = (n : R) • f := by sorry
