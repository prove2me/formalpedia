-- Prove2me | Theorems.hex_e0.hex_8c.Thm_GlobalTheory_HodgeChTwo_chTwo_changeFrame
-- name    : GlobalTheory.HodgeChTwo.chTwo_changeFrame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:59:10.079751+00:00
-- url     : https://prove2.me/theorems/e08c1f93-3b06-5bc3-a094-e29c5a46faee
-- title:
--   Hodge Ch Two: ch Two change Frame
-- statement:
--   The Hodge Ch Two construction uses the ch Two change Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoInvOfIsSymm.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChTwoInvOfIsSymm.lean#L13-L24

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
noncomputable section
open GlobalTheory GlobalTheory.HodgeChTwo
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem GlobalTheory.HodgeChTwo.chTwo_changeFrame {g : ℕ} {H A : E → Matrix (Fin g) (Fin g) ℂ} {z : E} (h : MContDiffAt 2 H z)
    (hu : IsUnit (H z).det) (hA : MContDiffAt 2 A z) (hAu : IsUnit (A z).det)
    (hA0 : ∀ᶠ x in 𝓝 z, ∀ η, mdbar A x η = 0) (ξ₁ η₁ ξ₂ η₂ : E) :
    chTwo (fun x => (A x)ᵀ * H x * (A x)ᴴᵀ) z ξ₁ η₁ ξ₂ η₂ = chTwo H z ξ₁ η₁ ξ₂ η₂ := by sorry
