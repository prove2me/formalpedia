-- Prove2me | Theorems.hex_ef.hex_bf.Thm_GlobalTheory_DualApprox_chartAt_of_finiteType
-- name    : GlobalTheory.DualApprox.chartAt_of_finiteType
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:10:24.208628+00:00
-- url     : https://prove2.me/theorems/efbf47f3-5011-5d48-9f4f-50bfa4c568ed
-- title:
--   Dual Approx: chart At of finite Type
-- statement:
--   The Dual Approx construction uses the chart At of finite Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyChartAffineOfChartFiniteType.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyChartAffineOfChartFiniteType.lean#L23-L31

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAdditiveLineBundleFamilyAffineStatement
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyChartAffineOfChartFiniteType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.DualApprox

theorem GlobalTheory.DualApprox.chartAt_of_finiteType : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), Fam A M → (∀ (T : Over (Sp R)) [IsAffine T.left], LocallyOfFiniteType T.hom → ∀ (N : LB (A ⊗ T).left), Fam A N → ChartAt A M N) → ∀ (T : Over (Sp R)) [IsAffine T.left] (N : LB (A ⊗ T).left), Fam A N → ChartAt A M N := by sorry
