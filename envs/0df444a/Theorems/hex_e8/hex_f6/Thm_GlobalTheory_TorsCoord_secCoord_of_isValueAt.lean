-- Prove2me | Theorems.hex_e8.hex_f6.Thm_GlobalTheory_TorsCoord_secCoord_of_isValueAt
-- name    : GlobalTheory.TorsCoord.secCoord_of_isValueAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:41:38.599252+00:00
-- url     : https://prove2.me/theorems/e8f64fd1-f466-55e0-919b-eccd9788b5b3
-- title:
--   Tors Coord: sec Coord of is Value At
-- statement:
--   The Tors Coord construction uses the sec Coord of is Value At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionSectionCoordsThetaTimesRoots.lean#L79-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionSectionCoordsThetaTimesRoots.lean#L79-L107

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_e2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRoots
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TorsCoord
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}} {T T' : Over S}

theorem GlobalTheory.TorsCoord.secCoord_of_isValueAt {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {R : Type} [CommRing R]
    {x : Sp R ⟶ S} {I : Type} {t : I → LB.Sec (LPow A L k (Over.mk x))} {w : Over.mk x ⟶ A}
    {τ : LB.Gen (LB.LinComb L (Y := (Over.mk x).left) (K := Fin 1) (fun _ => w.left) (fun _ => k))} (hτ : τ.IsGen)
    {v : I → R} (H : ∀ a, IsValueAt A L k (t a) w τ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (v a))) :
    SecCoord _ t (lift (𝟙 (Over.mk x)) w).left v := by sorry
