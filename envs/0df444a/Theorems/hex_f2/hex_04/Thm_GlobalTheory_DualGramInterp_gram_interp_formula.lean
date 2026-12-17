-- Prove2me | Theorems.hex_f2.hex_04.Thm_GlobalTheory_DualGramInterp_gram_interp_formula
-- name    : GlobalTheory.DualGramInterp.gram_interp_formula
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:03:17.983809+00:00
-- url     : https://prove2.me/theorems/f2047ce3-7cc2-5c26-b939-5e796473e207
-- title:
--   Dual Gram Interp: gram interp formula
-- statement:
--   The Dual Gram Interp construction uses the gram interp formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedNormInterpolationBound.lean#L79-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedNormInterpolationBound.lean#L79-L184

import Mathlib
import Definitions.hex_37.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoUniformlyOfFamAt
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_5c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedNormInterpolationBound
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec GlobalTheory.MetFam GlobalTheory.ShFam GlobalTheory.Toroidal GlobalTheory.CxPts
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DualGramInterp
open Matrix

theorem GlobalTheory.DualGramInterp.gram_interp_formula : ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (g : ℕ), g = ∑ τ, m τ → ∀ (Ψ : ι → Prop) (M₀ M : ∀ τ, Matrix (Fin (m τ)) (Fin (m τ)) ℂ), (∀ τ, (M₀ τ).PosDef) → (∀ τ, (M τ).PosDef) → ∀ (v : Fin g → ∀ τ, Fin (m τ) → ℂ) (G : ℝ → Matrix (Fin g) (Fin g) ℂ), (∀ s a b, G s a b = ∑ τ, HermFrame.form (if Ψ τ then GradedNorm.mix s (M₀ τ) (M τ) else GradedNorm.mixDual s (M₀ τ) (M τ))⁻¹ (v a τ) (v b τ)) → IsUnit (G 1).det → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s₀ ∈ Set.Ico (0 : ℝ) 1, ∀ s₁ ∈ Set.Ico (0 : ℝ) 1, s₁ ≠ s₀ → ∀ (l l₁ : ℂ) (V : Matrix (Fin g) (Fin g) ℂ), l = ((1 - s) / (1 - s₀) : ℝ) → l₁ = ((1 - s₁) / (1 - s₀) : ℝ) → V = G s₀ * (G 1)⁻¹ - 1 → IsUnit (1 + (1 - l) • V).det → G s = (1 + l • V + (l * (1 - l) / (l₁ * (1 - l₁))) • ((G s₁ * (G 1)⁻¹ - 1 - l₁ • V) * (1 + (1 - l₁) • V) * (1 + (1 - l) • V)⁻¹)) * G 1 := by sorry
