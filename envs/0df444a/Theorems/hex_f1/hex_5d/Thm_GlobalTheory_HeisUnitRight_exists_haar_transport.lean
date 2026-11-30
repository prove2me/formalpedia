-- Prove2me | Theorems.hex_f1.hex_5d.Thm_GlobalTheory_HeisUnitRight_exists_haar_transport
-- name    : GlobalTheory.HeisUnitRight.exists_haar_transport
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:06.069994+00:00
-- url     : https://prove2.me/theorems/f15d65c4-5f4c-48ed-9e73-123ab6859389
-- title:
--   Heis Unit Right: exists haar transport
-- statement:
--   The Heis Unit Right construction uses the exists haar transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartz.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartz.lean#L29-L40

import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.HeisUnitRight

theorem GlobalTheory.HeisUnitRight.exists_haar_transport {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] (e : X ≃ₜ+ Y)
    (μ : @Measure X (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ) :
    ∃ μ' : @Measure Y (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ' ∧
      (∀ f : Y → ℂ, ∫ y, f y ∂μ' = ∫ x, f (e x) ∂μ) ∧ (∀ f : Y → ENNReal, ∫⁻ y, f y ∂μ' = ∫⁻ x, f (e x) ∂μ) := by sorry
