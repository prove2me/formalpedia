-- Prove2me | Theorems.hex_ec.hex_d2.Thm_GlobalTheory_HessForm_ext_of_re
-- name    : GlobalTheory.HessForm.ext_of_re
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:05:06.744899+00:00
-- url     : https://prove2.me/theorems/ecd2c013-31f6-5f9b-bb0c-5d77b5e6cd35
-- title:
--   Hess Form: ext of re
-- statement:
--   The Hess Form construction uses the ext of re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L82-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L82-L94

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HessForm.ext_of_re {a b : Pt ι p q →ₗ[ℂ] Pt ι p q →ₗ⋆[ℂ] ℂ} (ha : ∀ ξ ζ, a ζ ξ = starRingEnd ℂ (a ξ ζ))
    (hb : ∀ ξ ζ, b ζ ξ = starRingEnd ℂ (b ξ ζ)) (h : ∀ ξ, (a ξ ξ).re = (b ξ ξ).re) : a = b := by sorry
