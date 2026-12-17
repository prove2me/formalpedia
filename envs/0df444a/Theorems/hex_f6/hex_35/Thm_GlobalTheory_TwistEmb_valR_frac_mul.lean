-- Prove2me | Theorems.hex_f6.hex_35.Thm_GlobalTheory_TwistEmb_valR_frac_mul
-- name    : GlobalTheory.TwistEmb.valR_frac_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:47:43.756233+00:00
-- url     : https://prove2.me/theorems/f635c1a2-607e-5177-960a-a710d79fe46a
-- title:
--   Twist Emb: val R frac mul
-- statement:
--   The Twist Emb construction uses the val R frac mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CocycleTrivialOnProjectiveCover.lean#L85-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CocycleTrivialOnProjectiveCover.lean#L85-L98

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_c7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CocycleTrivialOnProjectiveCover
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open GlobalTheory.Points GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TwistEmb

theorem GlobalTheory.TwistEmb.valR_frac_mul {A τ : Type} [CommRing A] [SetLike τ A] [AddSubgroupClass τ A] (𝒜 : ℕ → τ) [GradedRing 𝒜]
    {C : Type} [CommRing C] (y : Sp C ⟶ Proj 𝒜) {U₁ U₂ U₃ : (Proj 𝒜).Opens} {d : ℕ} {a b c : A}
    (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 d) (hc : c ∈ 𝒜 d) (h₁ : U₁ ≤ Proj.basicOpen 𝒜 c) (h₂ : U₂ ≤ Proj.basicOpen 𝒜 c)
    (h₃ : U₃ ≤ Proj.basicOpen 𝒜 b) (y₁ : ⊤ ≤ y ⁻¹ᵁ U₁) (y₂ : ⊤ ≤ y ⁻¹ᵁ U₂) (y₃ : ⊤ ≤ y ⁻¹ᵁ U₃) :
    valR y U₁ (frac 𝒜 U₁ a c ha hc h₁) =
      valR y U₂ (frac 𝒜 U₂ b c hb hc h₂) * valR y U₃ (frac 𝒜 U₃ a b ha hb h₃) := by sorry
