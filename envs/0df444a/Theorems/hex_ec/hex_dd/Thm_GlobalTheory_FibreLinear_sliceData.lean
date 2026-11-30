-- Prove2me | Theorems.hex_ec.hex_dd.Thm_GlobalTheory_FibreLinear_sliceData
-- name    : GlobalTheory.FibreLinear.sliceData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:00.895327+00:00
-- url     : https://prove2.me/theorems/ecddeea7-18a0-49e9-aab2-63d1af010389
-- title:
--   Fibre Linear: slice Data
-- statement:
--   The Fibre Linear construction uses the slice Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankPartialIntegrationProjection.lean#L105-L113

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_a6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankPartialIntegrationProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FibreLinear
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] GlobalTheory.FibreLinear.t2Space_of_isNonarchimedeanLocalField'

theorem GlobalTheory.FibreLinear.sliceData {ρ e d : ℕ} (Θ : Matrix (Fin (ρ + e)) (Fin d) k → ℂ)
    (hΘ : Θ ∈ GlobalTheory.WeilM.SB (Matrix (Fin (ρ + e)) (Fin d) k)) :
    (∀ Y₁, IsLocallyConstant (fun Y₂ => Θ (stack (Y₁, Y₂))) ∧ HasCompactSupport (fun Y₂ => Θ (stack (Y₁, Y₂)))) ∧
      IsLocallyConstant (fun Y₁ => fun Y₂ => Θ (stack (Y₁, Y₂))) ∧
      ∃ K : Set (Matrix (Fin ρ) (Fin d) k), IsCompact K ∧ ∀ Y₁, Y₁ ∉ K → ∀ Y₂, Θ (stack (Y₁, Y₂)) = 0 := by sorry
