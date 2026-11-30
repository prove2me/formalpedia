-- Prove2me | Theorems.hex_f7.hex_23.Thm_GlobalTheory_K5_TauGen_isOpen_setOf_apply
-- name    : GlobalTheory.K5.TauGen.isOpen_setOf_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:15:46.466435+00:00
-- url     : https://prove2.me/theorems/f7235947-a794-5d5a-94c6-cfc9bc340580
-- title:
--   Tau Gen: is Open set Of apply
-- statement:
--   The Tau Gen construction uses the is Open set Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTopologicalGeneratorTauTower.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTopologicalGeneratorTauTower.lean#L18-L37

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_d8.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QNotPthPowInClosureAlgebraicPadicIntStatement
import Definitions.hex_84.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTopologicalGeneratorTauTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial IntermediateField
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TauGen

theorem GlobalTheory.K5.TauGen.isOpen_setOf_apply {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
    (x : Ω) (P : Ω → Prop) : IsOpen {σ : Ω ≃ₐ[F] Ω | P (σ x)} := by sorry
