-- Prove2me | Theorems.hex_ef.hex_bf.Thm_GlobalTheory_CEval_eq_zero_of_projective
-- name    : GlobalTheory.CEval.eq_zero_of_projective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:56:59.730902+00:00
-- url     : https://prove2.me/theorems/efbfe735-a438-57bb-ae42-074f7bdd8841
-- title:
--   CEval: eq zero of projective
-- statement:
--   The CEval construction uses the eq zero of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHausdorffOfProjective.lean#L14-L26

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_2f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHausdorffOfProjective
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
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
open GlobalTheory GlobalTheory.CEval

theorem GlobalTheory.CEval.eq_zero_of_projective {O M : Type} [CommRing O] [AddCommGroup M] [Module O M]
    [Module.Projective O M] (p : ℕ) [IsHausdorff (Ideal.span {(p : O)}) O] (y : M)
    (h : ∀ m : ℕ, ∃ z : M, y = ((p : O) ^ m) • z) : y = 0 := by sorry
