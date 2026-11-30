-- Prove2me | Theorems.hex_ef.hex_c3.Thm_GlobalTheory_MaxCusp_span_emb_int
-- name    : GlobalTheory.MaxCusp.span_emb_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:42:59.537241+00:00
-- url     : https://prove2.me/theorems/efc36216-3c1b-5acf-a520-673858c348b4
-- title:
--   Max Cusp: span emb int
-- statement:
--   The Max Cusp construction uses the span emb int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L69-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L69-L107

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)

theorem GlobalTheory.MaxCusp.span_emb_int : Submodule.span ℝ {z : X.Ψ → ℂ | ∃ γ : E, IsIntegral ℤ γ ∧
    z = fun τ => τ.1 γ} = ⊤ := by sorry
