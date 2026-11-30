-- Prove2me | Theorems.hex_fe.hex_eb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RigidNormaliserGenerators_cmp_snd
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RigidNormaliserGenerators.cmp_snd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:00:56.03323+00:00
-- url     : https://prove2.me/theorems/feeb8905-9317-542d-ab78-6c63f30b5960
-- title:
--   Rigid Normaliser Generators: cmp snd
-- statement:
--   The Rigid Normaliser Generators construction uses the cmp snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RigidNormaliserGenerators.lean#L59-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/RigidNormaliserGenerators.lean#L59-L60

import Mathlib
import Definitions.hex_1b.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_H1algStatement
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_d6.hex_c4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpBijectiveUniformisation
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RigidNormaliserGenerators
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RigidNormaliserGenerators
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt comp1 addOf)
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] (G : Over (Spec (CommRingCat.of R)))
  (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.IndefiniteRowSideFullHecke.RigidNormaliserGenerators.cmp_snd : cmp G F ≫ (snd (TF (R := R) F) G).left = UnifPre.gFK (R := R) (G := G) F := by sorry
