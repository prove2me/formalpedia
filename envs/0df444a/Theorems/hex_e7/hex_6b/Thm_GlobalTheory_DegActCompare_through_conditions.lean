-- Prove2me | Theorems.hex_e7.hex_6b.Thm_GlobalTheory_DegActCompare_through_conditions
-- name    : GlobalTheory.DegActCompare.through_conditions
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:40:11.965799+00:00
-- url     : https://prove2.me/theorems/e76b6072-0e61-4b12-bd99-8f9c34dcf471
-- title:
--   Deg Act Compare: through conditions
-- statement:
--   The Deg Act Compare construction uses the through conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PsiGenOnInteriorOfPsiUnitOn.lean#L119-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PsiGenOnInteriorOfPsiUnitOn.lean#L119-L167

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable {O : Type} [CommRing O] [StarRing O] {D : DegPre R} [Module O D.X]

theorem GlobalTheory.DegActCompare.through_conditions (oa : D.OAct O) (w : O)
    (u : LB.Gen (LB.LinComb D.P.L (K := Fin 4)
      ![(padd D.P.A (𝟙 _) (oa.onB.act w)).left, 𝟙 D.P.A.left, (oa.onB.act w).left,
        (toUnit D.P.A ≫ η[D.P.A]).left] ![1, -2, -1, 2]))
    (v : LB.Gen (LB.LinComb D.P.L (TorusGraphMaps.graphφ D.P.A (oa.onB.act w)) TorusGraphMaps.graphε))
    (h : ∀ (Z : Scheme.{0}) (r : Z ⟶ D.P.A.left) (z : Z) (J), Good D.P.L z J →
      val u r z J = val v r z J * rigVal D (r ≫ D.P.A.hom) z J) :
    (LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (eSec D.P.A)) (LB.oneGen D.P.L) ↔
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ v (eSec D.P.A)) (LB.invGen D.P.L _ _ D.rig)) ∧
    ∀ y, (LB.Gen.Corr D.P.L _ _ _ _
        (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ u (D.xK y)))
        (LB.mulGen D.P.L _ _ _ _ (D.psi y) D.rigK) ↔
      LB.Gen.Corr D.P.L _ _ _ _
        (LB.mulGen D.P.L _ _ _ _ (D.tau y (w • y)) (LB.pullGen D.P.L _ _ v (D.xK y))) (D.psi y)) := by sorry
