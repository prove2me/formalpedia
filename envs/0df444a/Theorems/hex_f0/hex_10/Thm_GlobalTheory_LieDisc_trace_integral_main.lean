-- Prove2me | Theorems.hex_f0.hex_10.Thm_GlobalTheory_LieDisc_trace_integral_main
-- name    : GlobalTheory.LieDisc.trace_integral_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:51.041744+00:00
-- url     : https://prove2.me/theorems/f0102a1d-a8af-49c7-bb49-10a06dde6a19
-- title:
--   Lie Disc: trace integral main
-- statement:
--   The Lie Disc construction uses the trace integral main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndLatticeTraceIntegral.lean#L90-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndLatticeTraceIntegral.lean#L90-L93

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
import Definitions.hex_f3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieDisc
open NumberField Matrix Polynomial GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem GlobalTheory.LieDisc.trace_integral_main : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (Y : Matrix (Fin r) (Fin r) E),
    SelfDualLat G Λ → Y ∈ endLat Λ → IsIntegral ℤ Y.trace := by sorry
