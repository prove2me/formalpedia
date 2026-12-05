-- Prove2me | Theorems.hex_e4.hex_11.Thm_GlobalTheory_NMul_nmul_const
-- name    : GlobalTheory.NMul.nmul_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:26:49.848957+00:00
-- url     : https://prove2.me/theorems/e411b90b-f224-59a2-b188-75e6341809a2
-- title:
--   NMul: nmul const
-- statement:
--   The NMul construction uses the nmul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawNatMultipleAddMulLaws.lean#L23-L30

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_cf.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawPointsCommMonoidSubstHomStatement
import Definitions.hex_ae.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawNatMultipleAddMulLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NMul
variable {R : Type} [CommRing R] {d : ℕ}

theorem GlobalTheory.NMul.nmul_const (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (hμ : IsLaw μ) (n : ℕ) :
    ∀ i, constantCoeff (nmul μ n i) = 0 := by sorry
