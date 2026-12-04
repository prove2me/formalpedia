-- Prove2me | Theorems.hex_ff.hex_91.Thm_P2M_GlobalTheory_T_not_isUnit_coeff_of_coboundary_small__1871c7a4f60f
-- name    : P2M_GlobalTheory_T_not_isUnit_coeff_of_coboundary_small__1871c7a4f60f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:28.171169+00:00
-- url     : https://prove2.me/theorems/ff91fe4b-777c-536f-bf4c-37aebd1a01ae
-- title:
--   P2 M Global Theory T not is Unit coeff of coboundary small  1871c7a4f60f: P2 M Global Theory T not is Unit coeff of coboundary small  1871c7a4f60f
-- statement:
--   The P2 M Global Theory T not is Unit coeff of coboundary small  1871c7a4f60f construction uses the P2 M Global Theory T not is Unit coeff of coboundary small  1871c7a4f60f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmallStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmallStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_94.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmallStatement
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

theorem P2M_GlobalTheory_T_not_isUnit_coeff_of_coboundary_small__1871c7a4f60f : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O), IsLaw μ → ∀ t : MvPowerSeries (Fin d) O, (∀ i, ¬IsUnit (lin t i)) → (∀ α : Fin d ⊕ Fin d →₀ ℕ, (∃ i, ¬ p ∣ α i) → ¬IsUnit (coeff α (cob1 μ t))) → ∀ α : Fin d →₀ ℕ, (∃ i, ¬ p ∣ α i) → ¬IsUnit (coeff α t) := by sorry

alias «GlobalTheory».«T».«not_isUnit_coeff_of_coboundary_small'» := P2M_GlobalTheory_T_not_isUnit_coeff_of_coboundary_small__1871c7a4f60f
