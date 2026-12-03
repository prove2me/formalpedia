-- Prove2me | Theorems.hex_fa.hex_0b.Thm_GlobalTheory_LevActs_exists_lift_end
-- name    : GlobalTheory.LevActs.exists_lift_end
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:37.249452+00:00
-- url     : https://prove2.me/theorems/fa0b5f3c-b6f8-5a69-bec0-f756e0ffc136
-- title:
--   Lev Acts: exists lift end
-- statement:
--   The Lev Acts construction uses the exists lift end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelAutActsOnRaisedModel.lean#L42-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/LevelAutActsOnRaisedModel.lean#L42-L54

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MapToUniversalObjectUnique
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSimilitudeOfAutModLevelIdeal
import Definitions.hex_ab.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsObjTwistBySimilitude
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelAutActsOnRaisedModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.LevActs
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {U U' : Scheme.{0}} {F F' : Type} [Field F] [Field F'] {c : U ⟶ Sp F} {c' : U' ⟶ Sp F'} {t₀ : SAB H U}
  {t₀' : SAB H U'} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* F} {β' : O' →+* F'}

theorem GlobalTheory.LevActs.exists_lift_end {C' : Cpt c' t₀' β'} {C : Cpt c t₀ β} {b : O →+* O'} {r : U' ⟶ U} {ν : SABMap t₀' t₀ r}
    (a : C'.Above C b r ν) (hD : IsDedFrac β') (e' : U' ⟶ U') (n' : SABMap t₀' t₀' e') (ρ : C.X ⟶ C.X)
    (mu : SABMap C.t C.t ρ) (he' : e' ≫ c' = c') (hρ : ρ ≫ C.s = C.s) (hj : r ≫ C.j ≫ ρ = e' ≫ r ≫ C.j)
    (hφ : ν.φ ≫ C.m.φ ≫ mu.φ = n'.φ ≫ ν.φ ≫ C.m.φ) :
    ∃ (h : C'.X ⟶ C'.X) (mu' : SABMap C'.t C'.t h), h ≫ C'.s = C'.s ∧ C'.j ≫ h = e' ≫ C'.j ∧
      C'.m.φ ≫ mu'.φ = n'.φ ≫ C'.m.φ := by sorry
