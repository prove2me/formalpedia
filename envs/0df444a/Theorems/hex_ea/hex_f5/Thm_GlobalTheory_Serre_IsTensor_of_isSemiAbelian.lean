-- Prove2me | Theorems.hex_ea.hex_f5.Thm_GlobalTheory_Serre_IsTensor_of_isSemiAbelian
-- name    : GlobalTheory.Serre.IsTensor.of_isSemiAbelian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:17:59.34777+00:00
-- url     : https://prove2.me/theorems/eaf5fc63-f6f8-4bbd-9903-f1fe97fda04e
-- title:
--   Is Tensor: of is Semi Abelian
-- statement:
--   The Is Tensor construction uses the of is Semi Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1348-L1354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ShimuraVarieties/PowObjGeometricallyConnected.lean#L1348-L1354

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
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
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
open GlobalTheory.Serre.IsTensor
variable {O : Type} [CommRing O] {G H : Over S} [GrpObj G] [GrpObj H] [IsCommMonObj G]
  [IsCommMonObj H] {a : OAct O G} {b : OAct O H} {M : Type} [AddCommGroup M] [Module O M]
  (h : IsTensor H b G a M)
variable [Module.Finite O M] [Module.Projective O M]
include h

theorem GlobalTheory.Serre.IsTensor.of_isSemiAbelian (hG : IsSemiAbelian G) :
    Smooth H.hom ∧ IsSeparated H.hom ∧ QuasiCompact H.hom ∧ GeometricallyConnected H.hom := by sorry
