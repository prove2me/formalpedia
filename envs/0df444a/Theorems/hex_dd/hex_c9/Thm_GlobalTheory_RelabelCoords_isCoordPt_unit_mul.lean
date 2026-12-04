-- Prove2me | Theorems.hex_dd.hex_c9.Thm_GlobalTheory_RelabelCoords_isCoordPt_unit_mul
-- name    : GlobalTheory.RelabelCoords.isCoordPt_unit_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:12:17.170582+00:00
-- url     : https://prove2.me/theorems/ddc9feac-d4c2-596d-ba6f-921620ed4a09
-- title:
--   Relabel Coords: is Coord Pt unit mul
-- statement:
--   The Relabel Coords construction uses the is Coord Pt unit mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsCoordsRelabelledTwistedDataSeries.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ThetaPointsCoordsRelabelledTwistedDataSeries.lean#L16-L28

import Mathlib
import Definitions.hex_1b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WithISelf
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_33.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsThetaPtDown
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPointsCoordsRelabelledTwistedDataSeries
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Relabel
open GlobalTheory GlobalTheory.RelabelCoords

theorem GlobalTheory.RelabelCoords.isCoordPt_unit_mul {S : Scheme.{0}} {P : PolAV S} {k : ℕ} {T : Over S} {I : Type} {x : I → (T ⟶ P.A)}
    {z : T ⟶ P.A} {v w : I → Γ(T.left, ⊤)} (u : Γ(T.left, ⊤)ˣ) (h8 : ∀ i, v i = u.val * w i)
    (H : IsCoordPt P k x z w) : IsCoordPt P k x z v := by sorry
