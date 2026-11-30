-- Prove2me | Theorems.hex_f1.hex_1e.Thm_GlobalTheory_DeRham_GrpMor_coe_pull
-- name    : GlobalTheory.DeRham.GrpMor.coe_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:43:04.534162+00:00
-- url     : https://prove2.me/theorems/f11e2ec8-286f-5d58-8c2a-e61222b95f2f
-- title:
--   Grp Mor: coe pull
-- statement:
--   The Grp Mor construction uses the coe pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L135-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsKSValueOneOfRetraction.lean#L135-L136

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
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
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
open GlobalTheory.DeRham.GrpMor
variable {κ : DividedPowers I} {t : S ⟶ Sp R} {A : Over S} [GrpObj A]
  {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' : Over S'} [GrpObj A']
  {κ'' : DividedPowers I''} {t'' : S'' ⟶ Sp R''} {A'' : Over S''} [GrpObj A'']
  {σ : R →+* R'} {b : S' ⟶ S} {φ : A'.left ⟶ A.left}

theorem GlobalTheory.DeRham.GrpMor.coe_pull (m : GrpMor κ t A κ' t' A' σ b φ) (c : prim κ t A) :
    (m.pull c : Cris.H1 κ' (A'.hom ≫ t')) = m.isMor.pull1 c := by sorry
