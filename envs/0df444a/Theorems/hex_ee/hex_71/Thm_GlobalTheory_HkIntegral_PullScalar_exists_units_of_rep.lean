-- Prove2me | Theorems.hex_ee.hex_71.Thm_GlobalTheory_HkIntegral_PullScalar_exists_units_of_rep
-- name    : GlobalTheory.HkIntegral.PullScalar.exists_units_of_rep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:46:12.093259+00:00
-- url     : https://prove2.me/theorems/ee718377-0ca0-5451-9420-15195672733d
-- title:
--   Pull Scalar: exists units of rep
-- statement:
--   The Pull Scalar construction uses the exists units of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L102-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralScalarOfPulledBackGeneratorExtendsModel.lean#L102-L137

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
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]

theorem GlobalTheory.HkIntegral.PullScalar.exists_units_of_rep (G : Over (Sp V)) [GrpObj G] (hG : IsSemiAbelian G) {A : Scheme.{0}} {d : A ⟶ G.left}
    {q : A ⟶ Sp K} (hK : IsPullback d q G.hom (spMap (algebraMap V K))) {eK : Sp K ⟶ A}
    (heK : eK ≫ d = spMap (algebraMap V K) ≫ η[G].left) {M : LB G.left} (hM : M.IsLB)
    {Λ : Type} (W : Λ → A.Opens) (hW : ∀ x, ∃ κ, x ∈ W κ)
    (v : M.ι → Λ → PtUnit A) (hv : ∀ i κ, Rep (d ⁻¹ᵁ M.U i ⊓ W κ) (v i κ))
    (ht : ∀ (y : A) i i' κ κ', d y ∈ M.U i → d y ∈ M.U i' → y ∈ W κ → y ∈ W κ' →
      v i κ _ (𝟙 A) y = gm d y _ (M.g i i') * v i' κ' _ (𝟙 A) y)
    (ρ : M.ι → PtUnit (Sp V)) (hρ : ∀ i, Rep (η[G].left ⁻¹ᵁ M.U i) (ρ i))
    (hc : ∀ (y : Sp K) i, d (eK y) ∈ M.U i → ∃ κ, eK y ∈ W κ ∧ v i κ _ eK y = ρ i _ (spMap (algebraMap V K)) y) :
    ∃ B : ∀ i, Γ(G.left, M.U i)ˣ, ∀ (Y : Scheme.{0}) (f : Y ⟶ A) (y : Y) i κ, d (f y) ∈ M.U i → f y ∈ W κ →
      gm (f ≫ d) y (M.U i) (B i) = v i κ Y f y := by sorry
