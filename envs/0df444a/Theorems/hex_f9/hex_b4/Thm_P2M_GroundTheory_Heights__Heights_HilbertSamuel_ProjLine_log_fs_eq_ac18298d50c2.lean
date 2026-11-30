-- Prove2me | Theorems.hex_f9.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_log_fs_eq_ac18298d50c2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_log_fs_eq_ac18298d50c2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T03:19:31.112223+00:00
-- url     : https://prove2.me/theorems/f9b4970a-6261-44b3-91b3-2dee9d388dc7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line log fs eq ac18298d50c2: P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line log fs eq ac18298d50c2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line log fs eq ac18298d50c2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Proj Line log fs eq ac18298d50c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ArithModel.lean#L269-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ArithModel.lean#L269-L274

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_af.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsSmoothPts
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjLine
open scoped Topology
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_log_fs_eq_ac18298d50c2 : (fun z => Real.log ((fsMetric J).ρ z)) = fun z => (1 / 2) * Real.log (normSqE z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ProjLine».«log_fs_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_log_fs_eq_ac18298d50c2
