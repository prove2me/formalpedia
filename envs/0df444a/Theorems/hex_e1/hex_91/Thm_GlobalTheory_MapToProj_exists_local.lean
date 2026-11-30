-- Prove2me | Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
-- name    : GlobalTheory.MapToProj.exists_local
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:42:08.425887+00:00
-- url     : https://prove2.me/theorems/e1915400-93c9-5031-967f-76c712d87f85
-- title:
--   Map To Proj: exists local
-- statement:
--   The Map To Proj construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsHomOfVeryAmpleBy.lean#L122-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsHomOfVeryAmpleBy.lean#L122-L150

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.MapToProj
open MvPolynomial TopologicalSpace SecRingIso LBGerm
variable {R : Type} [CommRing R] {X X' Y Z : Scheme.{0}} {H : LB X} {H' : LB X'} {n : ℕ}
  {s : Fin (n + 1) → H.Sec} {s' : Fin (n + 1) → H'.Sec}

theorem GlobalTheory.MapToProj.exists_local (f : X ⟶ Spec (CommRingCat.of R)) (f' : X' ⟶ Spec (CommRingCat.of R)) {i : Fin (n + 1)}
    (ha : IsAffineOpen (nonzeroLocus (s i))) {r : Fin (n + 1) → Γ(X, nonzeroLocus (s i))}
    (hr : IsRatioFamily s i r) (hs : Function.Surjective (eval₂Hom (cst f _) r))
    {r' : Fin (n + 1) → Γ(X', nonzeroLocus (s' i))} (hr' : IsRatioFamily s' i r')
    (hk : RingHom.ker (eval₂Hom (cst f _) r) ≤ RingHom.ker (eval₂Hom (cst f' _) r')) :
    ∃ φ : (nonzeroLocus (s' i)).toScheme ⟶ X, φ ≫ f = (nonzeroLocus (s' i)).ι ≫ f' ∧
      Propor s s' φ (nonzeroLocus (s' i)).ι := by sorry
