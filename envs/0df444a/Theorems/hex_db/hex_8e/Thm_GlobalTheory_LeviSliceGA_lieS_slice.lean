-- Prove2me | Theorems.hex_db.hex_8e.Thm_GlobalTheory_LeviSliceGA_lieS_slice
-- name    : GlobalTheory.LeviSliceGA.lieS_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:11.203154+00:00
-- url     : https://prove2.me/theorems/db8e3e1c-dd41-5b35-9040-ee731c07887e
-- title:
--   Levi Slice GA: lie S slice
-- statement:
--   The Levi Slice GA construction uses the lie S slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L96-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSliceSmoothAndMatrixUnitAction.lean#L96-L109

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_e3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSliceSmoothAndMatrixUnitAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep Matrix Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.LeviSliceGA
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a r : ℕ}

theorem GlobalTheory.LeviSliceGA.lieS_slice (hr : r ≤ a) (m₁ : GA E r) (f : Sm E a) (p p' : Fin (a - r)) (ψ : Sm E (a - r))
    (hψ : ψ.1 = fun m₂ : GA E (a - r) => f.1 (GlobalTheory.LeviGA.blkGL hr (m₁, m₂))) (x : Cinf E) (m₂ : GA E (a - r)) :
    (lieS E (a - r) p p' x ψ).1 m₂ =
      (lieS E a (GlobalTheory.LeviGA.blkEquiv hr (Sum.inr p)) (GlobalTheory.LeviGA.blkEquiv hr (Sum.inr p')) x f).1
        (GlobalTheory.LeviGA.blkGL hr (m₁, m₂)) := by sorry
