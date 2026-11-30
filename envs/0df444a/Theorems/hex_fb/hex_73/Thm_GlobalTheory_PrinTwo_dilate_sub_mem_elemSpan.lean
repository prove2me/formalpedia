-- Prove2me | Theorems.hex_fb.hex_73.Thm_GlobalTheory_PrinTwo_dilate_sub_mem_elemSpan
-- name    : GlobalTheory.PrinTwo.dilate_sub_mem_elemSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:42.407632+00:00
-- url     : https://prove2.me/theorems/fb73732d-4650-4a30-a02d-42c18ad966ab
-- title:
--   Prin Two: dilate sub mem elem Span
-- statement:
--   The Prin Two construction uses the dilate sub mem elem Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L210-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L210-L269

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo
open Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.dilate_sub_mem_elemSpan (Φ : k → ℂ) (hΦ : IsLC Φ) (hΦ' : IsCS Φ) (a : kˣ) :
    (fun x => Φ (a * x) - ((absPow k 1 a : ℂˣ) : ℂ)⁻¹ * Φ x) ∈ elemSpan k := by sorry
