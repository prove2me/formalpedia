-- Prove2me | Theorems.hex_dc.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_abs_geoNum_le_528978646415
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_abs_geoNum_le_528978646415
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:20.88413+00:00
-- url     : https://prove2.me/theorems/dc11eb96-1f19-5716-866c-85914e0b6bdc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel abs geo Num le 528978646415: P2 M Ground Theory Heights  Heights Hilbert Samuel abs geo Num le 528978646415
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel abs geo Num le 528978646415 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel abs geo Num le 528978646415 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L118-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PModulePieceHilbert.lean#L118-L126

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_abs_geoNum_le_528978646415 [DecidableEq K] (n : ℕ) (V : Ideal (MRing ι)) (hS : SymmAt n V) (x : K → ℤ) :
    |(geoNum n V (fun _ => x) : ℝ)| ≤ coefB n V * nrm x ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«abs_geoNum_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_abs_geoNum_le_528978646415
