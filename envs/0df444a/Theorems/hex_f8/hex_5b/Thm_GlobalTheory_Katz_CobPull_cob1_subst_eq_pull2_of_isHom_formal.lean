-- Prove2me | Theorems.hex_f8.hex_5b.Thm_GlobalTheory_Katz_CobPull_cob1_subst_eq_pull2_of_isHom_formal
-- name    : GlobalTheory.Katz.CobPull.cob1_subst_eq_pull2_of_isHom_formal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:32:09.458584+00:00
-- url     : https://prove2.me/theorems/f85b6265-4f13-5e4d-aa30-ef130b22ed07
-- title:
--   Cob Pull: cob1 subst eq pull2 of is Hom formal
-- statement:
--   The Cob Pull construction uses the cob1 subst eq pull2 of is Hom formal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Cob1SubstEqPull2OfIsHom.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Cob1SubstEqPull2OfIsHom.lean#L12-L41

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
import Definitions.hex_b8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1SubstEqPull2OfIsHom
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
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.CobPull

theorem GlobalTheory.Katz.CobPull.cob1_subst_eq_pull2_of_isHom_formal : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), ∀ (ν : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (φ : Fin d → MvPowerSeries (Fin d) R), (∀ i, constantCoeff (μ i) = 0) → (∀ i, constantCoeff (ν i) = 0) → IsHom μ ν φ → ∀ f : MvPowerSeries (Fin d) R, cob1 μ (subst φ f) = pull2 φ (cob1 ν f) := by sorry
