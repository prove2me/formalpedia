-- Prove2me | Theorems.hex_e9.hex_29.Thm_GlobalTheory_ThFr_mul_per_smul_eq_sum
-- name    : GlobalTheory.ThFr.mul_per_smul_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:31:39.375796+00:00
-- url     : https://prove2.me/theorems/e9294e76-c5f1-5540-a2fe-b0e8a22e8976
-- title:
--   Th Fr: mul per smul eq sum
-- statement:
--   The Th Fr construction uses the mul per smul eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/IsHarmonicAndMemMinorSpan.lean#L90-L99

import Mathlib
import Definitions.hex_a6.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowCoefficientBounds
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_b7.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsSymplecticCoordinatesAdapted
import Definitions.hex_d3.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHarmonicAndMemMinorSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}

theorem GlobalTheory.ThFr.mul_per_smul_eq_sum (x : Frame X.Ψ r) (s : X.Ψ → ℂ) (α : E) (v : Fin r → E)
    (p : X.Ψ × Fin r) : s p.1 * per X x (α • v) p =
      ∑ τ, s τ * (τ.1 α * perGe X x v τ p + conj (τ.1 α) * perLt X x v τ p) := by sorry
