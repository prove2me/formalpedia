-- Prove2me | Theorems.hex_f1.hex_01.Thm_GlobalTheory_Harm_isHarmonic_minorProd
-- name    : GlobalTheory.Harm.isHarmonic_minorProd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:02.217803+00:00
-- url     : https://prove2.me/theorems/f1012908-6cf9-5800-843d-3440eba370c0
-- title:
--   Harm: is Harmonic minor Prod
-- statement:
--   The Harm construction uses the is Harmonic minor Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L145-L150

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ] {ι ι' : Type*}

theorem GlobalTheory.Harm.isHarmonic_minorProd [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    {ε : T → Fin p → κ → R} {φ : T → Fin q → κ → R} (h : IsPerp ε φ) :
    IsHarmonic (minorProd c c' ε φ) := by sorry
