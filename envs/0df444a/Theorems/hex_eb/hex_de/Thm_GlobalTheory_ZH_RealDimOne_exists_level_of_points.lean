-- Prove2me | Theorems.hex_eb.hex_de.Thm_GlobalTheory_ZH_RealDimOne_exists_level_of_points
-- name    : GlobalTheory.ZH.RealDimOne.exists_level_of_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:03.515569+00:00
-- url     : https://prove2.me/theorems/ebde1475-d171-506a-b044-1706b01cb575
-- title:
--   Real Dim One: exists level of points
-- statement:
--   The Real Dim One construction uses the exists level of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaSystemGenusOne.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsThetaSystemGenusOne.lean#L33-L61

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_25.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsPrimitiveRootPadicInt
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RealDimOne
open GlobalTheory.TorsionGenerators GlobalTheory.ZH.DimZero NumberField

theorem GlobalTheory.ZH.RealDimOne.exists_level_of_points (hL : Laws) {R K : Type} [CommRing R] [Field K] (P₀ : PolAV (Sp R))
    [IsCommMonObj P₀.A] (j : R →+* K) {M : ℕ} (hM : (M : K) ≠ 0) {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ M)
    (b : Fin (2 * P₀.g) → (Over.mk (spMap j) ⟶ P₀.A)) (hb : ∀ i, b i ^ M = 1)
    (hw : ∀ i l, WeilIs P₀.A P₀.L M (b i) (b l) (unitOn (ζ ^ stdSymp P₀.g i l))) :
    ∃ (P : PolAV (Sp K)) (φ : P.A.left ⟶ P₀.A.left), IsPolFibre j P₀ P φ ∧
      Nonempty (Out.Level P M (unitOn ζ)) := by sorry
