-- Prove2me | Theorems.hex_de.hex_ee.Thm_GlobalTheory_HkIntegral_PullScalar_exists_units_quot
-- name    : GlobalTheory.HkIntegral.PullScalar.exists_units_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:46:12.243576+00:00
-- url     : https://prove2.me/theorems/deee5139-f867-56d9-91a8-14b39addbc8e
-- title:
--   Pull Scalar: exists units quot
-- statement:
--   The Pull Scalar construction uses the exists units quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L231-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L231-L315

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.HkIntegral.PullScalar.exists_units_quot {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {X₀ : Scheme.{0}} {L₀ : LB X₀} (hL₀ : L₀.IsLB)
    {G G' : SAB H (Sp V)} {t t' : SAB H (Sp K)} {m₂ : SABMap t G (spMap (algebraMap V K))}
    {n₂ : SABMap t' G' (spMap (algebraMap V K))} {m₁ : t.G.left ⟶ X₀} {n₁ : t'.G.left ⟶ X₀}
    {w₁ : LB.Iso t.PP.L (L₀.pull m₁)} {w₁' : LB.Iso t'.PP.L (L₀.pull n₁)} {w₂ : LB.Iso t.PP.L (G.PP.L.pull m₂.φ)}
    {w₂' : LB.Iso t'.PP.L (G'.PP.L.pull n₂.φ)} (h₁ : PGen w₁) (h₁' : PGen w₁') (h₂ : RigIso m₂ w₂) (h₂' : RigIso n₂ w₂')
    {ψ : t.G.left ⟶ t'.G.left} {F : G.G.left ⟶ G'.G.left} (hψ : ψ ≫ n₂.φ = m₂.φ ≫ F) (eK : Sp K ⟶ t.G.left)
    (heK : eK = eSec t.G) (eψ : eK ≫ ψ = eSec t'.G) (eF : eSec G.G ≫ F = eSec G'.G) (k : ℤ)
    (b : L₀.ι → L₀.ι → PtUnit t.G.left) (hb : ∀ j j', Rep (m₁ ⁻¹ᵁ L₀.U j ⊓ ψ ⁻¹ᵁ n₁ ⁻¹ᵁ L₀.U j') (b j j'))
    (tb : ∀ (z : t.G.left) j j' i i', m₁ z ∈ L₀.U j → n₁ (ψ z) ∈ L₀.U j' → m₁ z ∈ L₀.U i → n₁ (ψ z) ∈ L₀.U i' →
      b j j' _ (𝟙 _) z = gm (𝟙 _ ≫ m₁) z _ (L₀.g j i) ^ k * gm ((𝟙 _ ≫ ψ) ≫ n₁) z _ (L₀.g j' i') ^ (-1 : ℤ) *
        b i i' _ (𝟙 _) z)
    (rb : ∀ (z : Sp K) κ κ', eK z ∈ t.PP.L.U κ → ψ (eK z) ∈ t'.PP.L.U κ' → ∃ j j', m₁ (eK z) ∈ L₀.U j ∧
      n₁ (ψ (eK z)) ∈ L₀.U j' ∧ b j j' _ eK z = (gw w₁ eK z j κ * rigVal t κ _ (𝟙 _) z) ^ k *
        (gw w₁' (eK ≫ ψ) z j' κ' * rigVal t' κ' _ (𝟙 _) z) ^ (-1 : ℤ))
    (ν' : G'.PP.L.ι) (ν : G.PP.L.ι) :
    ∃ B : Γ(G.G.left, F ⁻¹ᵁ G'.PP.L.U ν' ⊓ G.PP.L.U ν)ˣ, ∀ (z : t.G.left) j j' κ κ',
      m₂.φ z ∈ F ⁻¹ᵁ G'.PP.L.U ν' ⊓ G.PP.L.U ν → m₁ z ∈ L₀.U j → n₁ (ψ z) ∈ L₀.U j' → z ∈ t.PP.L.U κ →
      ψ z ∈ t'.PP.L.U κ' → gm m₂.φ z _ B = (b j j' _ (𝟙 _) z)⁻¹ * gw w₁ (𝟙 _) z j κ ^ k * (gw w₂ (𝟙 _) z ν κ ^ k)⁻¹ *
        (gw w₁' (𝟙 _ ≫ ψ) z j' κ')⁻¹ * gw w₂' (𝟙 _ ≫ ψ) z ν' κ' := by sorry
