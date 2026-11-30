-- Prove2me | Theorems.hex_dc.hex_9e.Thm_GlobalTheory_SuperconnSmooth_imPart_inv
-- name    : GlobalTheory.SuperconnSmooth.imPart_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:06:19.789036+00:00
-- url     : https://prove2.me/theorems/dc9e5818-7932-4a73-872c-33de5a93c773
-- title:
--   Superconn Smooth: im Part inv
-- statement:
--   The Superconn Smooth construction uses the im Part inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnSuperconn.lean#L68-L75

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem GlobalTheory.SuperconnSmooth.imPart_inv (b : E) (hd : ((τ b).map Complex.im).det ≠ 0) :
    (imPart τ b)⁻¹ = ((τ b).map Complex.im)⁻¹.map (fun t : ℝ => (t : ℂ)) := by sorry
