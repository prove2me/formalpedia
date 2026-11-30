-- Prove2me | Theorems.hex_de.hex_0d.Thm_GlobalTheory_SiegelMoeb_im_moeb
-- name    : GlobalTheory.SiegelMoeb.im_moeb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:36.542879+00:00
-- url     : https://prove2.me/theorems/de0d3f10-b960-48e2-847d-6db484e6341c
-- title:
--   Siegel Moeb: im moeb
-- statement:
--   The Siegel Moeb construction uses the im moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoebImaginaryPartTransform.lean#L73-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoebImaginaryPartTransform.lean#L73-L126

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.SiegelMoeb

theorem GlobalTheory.SiegelMoeb.im_moeb : ∀ {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ), T.IsSymm →
    IsUnit (den γ T) → (moeb γ T).map (fun t => (t.im : ℂ)) =
      ((den γ T)⁻¹)ᴴ * T.map (fun t => (t.im : ℂ)) * (den γ T)⁻¹ := by sorry
