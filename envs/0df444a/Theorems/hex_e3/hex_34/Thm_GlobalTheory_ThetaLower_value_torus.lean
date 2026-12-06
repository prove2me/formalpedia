-- Prove2me | Theorems.hex_e3.hex_34.Thm_GlobalTheory_ThetaLower_value_torus
-- name    : GlobalTheory.ThetaLower.value_torus
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:45:01.967653+00:00
-- url     : https://prove2.me/theorems/e334c033-b5e0-50a6-8e8a-7762e3b5b49c
-- title:
--   Theta Lower: value torus
-- statement:
--   The Theta Lower construction uses the value torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumLeFinsumOfSurjectsOntoFinset.lean#L190-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumLeFinsumOfSurjectsOntoFinset.lean#L190-L230

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_76.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_AnChart
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_56.hex_92.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupGenTies
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_GCauchyHolds
import Definitions.hex_f0.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_SemicharUnitFrame
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_AppellHumbertSectionEntireWithFactor
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_RelabellingGoodEmbeddingIsTypeFn
import Definitions.hex_3c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleValuePeriods
import Definitions.hex_a2.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivLevelSqEqAlpha
import Definitions.hex_da.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HmEqDiagonal
import Definitions.hex_ff.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfRows
import Definitions.hex_f5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsTorusAtOfIsTorusOf
import Definitions.hex_ea.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivProdFockEqTranslate
import Definitions.hex_fe.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsPiActLOfIsTorusOf
import Definitions.hex_3c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsRepsLevelTranslates
import Definitions.hex_a3.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DatumNsmulEqZero
import Definitions.hex_75.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DeterminantBlockProductRenameTorusPolynomial
import Definitions.hex_97.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumLeFinsumOfSurjectsOntoFinset
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaLower
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal GlobalTheory.BlockTh GlobalTheory.EtaAn
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open Classical

theorem GlobalTheory.ThetaLower.value_torus {H : Host E} {Dw : Datum H} (T : I2.PT E) {g n : ℕ} (e : Fin g ≃ Lt1 Dw)
    (ψ : (Fin g → ℂ) ≃ₗ[ℂ] I2.Vsp T.dim) (Hm : Matrix (Fin g) (Fin g) ℂ) (θ : (Fin g → ℂ) → ℂ)
    (hH : ∀ z w, I2.Hf (ψ z) (ψ w) = hermForm Hm z w) (hθ : Differentiable ℂ θ)
    (rl : (E →+* ℂ) → (E →+* ℂ)) (hd : ∀ τ, Dw.mult τ ≤ T.dim (rl τ)) (t : ℂ)
    (hrow : ∀ j, ∃ h : ((e j).2 : ℕ) < T.dim (rl (e j).1), ψ (Pi.single j 1) =
      t • EuclideanSpace.single (⟨rl (e j).1, ⟨(e j).2, h⟩⟩ : I2.Idx T.dim) (1 : ℂ))
    (α : 𝓞 E) (M : ℕ) (hα : α * H.bar α = (M : 𝓞 E)) (Q : MvPolynomial (LtN Dw n) ℂ) (κ : ℂ)
    (hκ : ∀ m ∈ Q.support, (m.prod fun ℓ k => rl ℓ.1 ((H.bar α : 𝓞 E) : E) ^ k) = κ)
    (a : Fin n → Fin g → ℂ) :
    I2.polyDeriv Q (letDir e) (fun z => ∏ b, fock Hm ((M : ℤ) ^ 2) (a b) (fun w => θ ((M : ℂ) • w)) (z b)) 0 =
      κ * I2.polyDeriv Q (fun ℓ => t • I2.dir ((ℓ.2.2, ⟨rl ℓ.1, Fin.castLE (hd ℓ.1) ℓ.2.1⟩) : I2.Letter n T.dim))
        (T.U M (fun b => I2.act (H.bar α) (-ψ (a b))) (I2.s0 T (vspActL α) fun v => θ (ψ.symm (v 0)))) 0 := by sorry
