-- Prove2me | Theorems.hex_e7.hex_a0.Thm_GlobalTheory_PullExpField_term
-- name    : GlobalTheory.PullExpField.term
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:35:59.74615+00:00
-- url     : https://prove2.me/theorems/e7a09611-197a-5c0a-9f29-f4323c4347e7
-- title:
--   Pull Exp Field: term
-- statement:
--   The Pull Exp Field construction uses the term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SecLinIffComb.lean#L172-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SecLinIffComb.lean#L172-L219

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionCommutesPullbackCmEndoFourLeStatement
import Definitions.hex_f3.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionPullbackSourceLevelOneStatement
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegralStatement
import Definitions.hex_3e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralExpansionUniqueOfUniformizationStatement
import Definitions.hex_0b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralDegenerationFamilyBaseChangeExtensionFieStatement
import Definitions.hex_6c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlExtensionFieldOfFractionStatement
import Definitions.hex_fa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PullAlLinearCombinationStatement
import Definitions.hex_05.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecLinIffComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.PullExpField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]

theorem GlobalTheory.PullExpField.term (hL : Laws) (U : Unif (maximalIdeal V) D A G) {O : Type} [Ring O] [StarRing O] [Module O D.toPre.X]
    (oa : D.toPre.OAct O) (a : O) (φ : G ⟶ G) (k N : ℕ) (hk : 1 ≤ k)
    (hB : ∀ (s : U.SecK k) (E : Fam D.toPre (FractionRing V) k), U.Expands k s E → ∀ s' : U.SecK (k * N),
      IsPullByEnd U φ k N s s' → ∃ E' : Fam D.toPre (FractionRing V) (k * N), U.Expands (k * N) s' E' ∧
        PullAl D (FractionRing V) oa a k N E E')
    (u : LB.Gen (LB.LinComb U.LG.L (K := Fin 2) ![gK, endK φ ≫ gK] ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hu : u.IsGen)
    (hc : LB.Gen.Corr U.LG.L _ _ _ _ (LB.pullGen U.LG.L _ _ u unitK)
      (LB.pullGen U.LG.L _ _ (GeneratorPullback.powGen U.LG.L _ _ U.LG.rig (k * (N - 1))) (jK V)))
    (F : Type) [Field F] [Algebra (FractionRing V) F]
    (σ : H0 U.LG.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α) (hf : ∀ e, U.ExpandsAt e k σ f) :
    ∃ (t : V) (σ' : H0 U.LG.L (k * N)) (f' : ∀ α : D.toPre.X, D.toPre.SecB (k * N) α)
      (θ : Fam D.toPre F k) (θ' : Fam D.toPre F (k * N)), t ≠ 0 ∧ (∀ e, U.ExpandsAt e (k * N) σ' f') ∧
      IsBC D.toPre F θ f ∧ IsBC D.toPre F θ' f' ∧ PullAl D F oa a k N (toF V F t • θ) θ' ∧
      ∀ (Z : Scheme.{0}) (r : Z ⟶ pullback G.hom (jK V)) (z : Z) (J), Good U.LG.L z J →
        sval σ' (r ≫ gK) z J = constVal (r ≫ pullback.snd G.hom (jK V) ≫ jK V) z t *
          (sval σ ((r ≫ endK φ) ≫ gK) z J * (val u r z J).val) := by sorry
