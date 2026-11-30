-- Prove2me | Theorems.hex_f7.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_XR_isProjOver_comp_spMap_int
-- name    : GlobalTheory.CompanionTheory.Ar.XR.isProjOver_comp_spMap_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:47:05.213871+00:00
-- url     : https://prove2.me/theorems/f797385d-730d-5b0e-b1ec-7ad145fc928e
-- title:
--   XR: is Proj Over comp sp Map int
-- statement:
--   The XR construction uses the is Proj Over comp sp Map int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectiveOverRestrictInt.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectiveOverRestrictInt.lean#L13-L22

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_ee.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsOpenImmersionQuotient
import Definitions.hex_2d.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR

theorem GlobalTheory.CompanionTheory.Ar.XR.isProjOver_comp_spMap_int : ∀ (o : Type) [CommRing o] [Module.Finite ℤ o] (X : Scheme.{0}) (s : X ⟶ Sp o),
    IsProjOver s → IsProjOver (s ≫ spMap (Int.castRingHom o)) := by sorry
