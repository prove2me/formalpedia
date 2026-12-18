-- Prove2me | Theorems.hex_de.hex_3c.Thm_GlobalTheory_UCanon_spMap_isDominant_of_injective
-- name    : GlobalTheory.UCanon.spMap_isDominant_of_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T05:17:17.1847+00:00
-- url     : https://prove2.me/theorems/de3c7a4d-d5fb-5340-ac99-50cf7e79f0fb
-- title:
--   UCanon: sp Map is Dominant of injective
-- statement:
--   The UCanon construction uses the sp Map is Dominant of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTautologicalChartVersality.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTautologicalChartVersality.lean#L14-L18

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFractionRingMap
import Definitions.hex_b7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCanonicalFamilyThroughDegeneratingFamilyStatement
import Definitions.hex_b2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalFamilyIsPointRigidTautologicalChartStatement
import Definitions.hex_f6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalChartVersality
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon

theorem GlobalTheory.UCanon.spMap_isDominant_of_injective {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) : IsDominant (spMap f) := by sorry
