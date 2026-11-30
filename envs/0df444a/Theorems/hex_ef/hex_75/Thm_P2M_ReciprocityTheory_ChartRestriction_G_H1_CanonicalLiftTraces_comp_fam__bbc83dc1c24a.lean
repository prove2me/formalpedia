-- Prove2me | Theorems.hex_ef.hex_75.Thm_P2M_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftTraces_comp_fam__bbc83dc1c24a
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftTraces_comp_fam__bbc83dc1c24a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:30:05.390419+00:00
-- url     : https://prove2.me/theorems/ef751437-e889-596f-b3e8-0ed2a3dec5e2
-- title:
--   P2 M Reciprocity Theory Chart Restriction G H1 Canonical Lift Traces comp fam  bbc83dc1c24a: P2 M Reciprocity Theory Chart Restriction G H1 Canonical Lift Traces comp fam  bbc83dc1c24a
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G H1 Canonical Lift Traces comp fam  bbc83dc1c24a construction uses the P2 M Reciprocity Theory Chart Restriction G H1 Canonical Lift Traces comp fam  bbc83dc1c24a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/CanonicalLiftTraces.lean#L20-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/CanonicalLiftTraces.lean#L20-L33

import Definitions.hex_4d.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftEigen
import Definitions.hex_08.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftTraces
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftTraces
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]

theorem P2M_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftTraces_comp_fam__bbc83dc1c24a {T : Over (Spec (CommRingCat.of V))} (X : T ⟶ DegPre.BF D.toPre F) (ξ : D.toPre.X) (i : Fin 4) :
    X.left ≫ DegPre.famφ D.toPre F ξ i =
      (![X ≫ DegPre.prB D.toPre F, (X ≫ DegPre.prB D.toPre F) * cP D.toPre T ξ, cP D.toPre T ξ, 1] i).left := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«H1».«CanonicalLiftTraces».«comp_famφ» := P2M_ReciprocityTheory_ChartRestriction_G_H1_CanonicalLiftTraces_comp_fam__bbc83dc1c24a
