-- Prove2me | Theorems.hex_e0.hex_c4.Thm_GlobalTheory_T_formalGroupLawCoboundary_swap_sub_rules
-- name    : GlobalTheory.T.formalGroupLawCoboundary_swap_sub_rules
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:44.475693+00:00
-- url     : https://prove2.me/theorems/e0c49dd0-f8b0-554b-bda3-4f65e3f34d15
-- title:
--   T: formal Group Law Coboundary swap sub rules
-- statement:
--   The T construction uses the formal Group Law Coboundary swap sub rules property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundarySwapSubRulesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupLawCoboundarySwapSubRulesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_45.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySwapSubRules
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ee.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySwapSubRulesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formalGroupLawCoboundary_swap_sub_rules : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ (c c' : MvPowerSeries (Fin d ⊕ Fin d) R) (f f' : MvPowerSeries (Fin d) R), cob2 μ (c - c') = cob2 μ c - cob2 μ c' ∧ swap (c - c') = swap c - swap c' ∧ cob1 μ (f - f') = cob1 μ f - cob1 μ f' := by sorry
