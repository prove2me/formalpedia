-- Prove2me | Theorems.hex_dd.hex_b8.Thm_P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5
-- name    : P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:31:15.079318+00:00
-- url     : https://prove2.me/theorems/ddb89bc9-34a2-5ff9-b2df-276409b90f81
-- title:
--   P2 M Level Tower Alt Comparison  loc Re orbit 177f3fcdd8a5: P2 M Level Tower Alt Comparison  loc Re orbit 177f3fcdd8a5
-- statement:
--   The P2 M Level Tower Alt Comparison  loc Re orbit 177f3fcdd8a5 construction uses the P2 M Level Tower Alt Comparison  loc Re orbit 177f3fcdd8a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L96-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L96-L114

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]

theorem P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5 (L : HermLine J) {U : Set X} (hU : IsOpen U) {s s' : X → (Σ k, J k) → ℂ}
    (hs : ∀ p, A.HoloOn U fun y => s y p) (hs' : ∀ p, A.HoloOn U fun y => s' y p) (hne : ∀ y ∈ U, ∀ k, ∃ i, s' y ⟨k, i⟩ ≠ 0)
    (ho : ∀ y ∈ U, SameOrbit (s y) (s' y)) {x : X} (hx : x ∈ U) :
    LocRe A (fun y => Real.log (L.h (s y)) - Real.log (L.h (s' y))) x := by sorry

alias «LevelTowerAlt».«Comparison₂».«locRe_orbit» := P2M_LevelTowerAlt_Comparison__locRe_orbit_177f3fcdd8a5
