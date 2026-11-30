-- Prove2me | Theorems.hex_fe.hex_5e.Thm_GlobalTheory_ImSymmChTwo_trace_sym_combo
-- name    : GlobalTheory.ImSymmChTwo.trace_sym_combo
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:17.811436+00:00
-- url     : https://prove2.me/theorems/fe5e7858-46b2-40b8-90e6-1ed74c6f3e1c
-- title:
--   Im Symm Ch Two: trace sym combo
-- statement:
--   The Im Symm Ch Two construction uses the trace sym combo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoImaginaryPartSymmetricZero.lean#L11-L26

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtTwoOfDifferentiableOnOpenStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoImaginaryPartSymmetricZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ImSymmChTwo
open Complex ComplexConjugate

theorem GlobalTheory.ImSymmChTwo.trace_sym_combo {n : Type} [Fintype n] {P A₁ A₂ B₁ B₂ : Matrix n n ℂ}
    (hP : Pᵀ = P) (hA₁ : A₁ᵀ = A₁) (hA₂ : A₂ᵀ = A₂) (hB₁ : B₁ᵀ = B₁) (hB₂ : B₂ᵀ = B₂) :
    (P * B₁ * P * A₁ * (P * B₂ * P * A₂)).trace + (P * B₂ * P * A₂ * (P * B₁ * P * A₁)).trace
      - (P * B₂ * P * A₁ * (P * B₁ * P * A₂)).trace
      - (P * B₁ * P * A₂ * (P * B₂ * P * A₁)).trace = 0 := by sorry
