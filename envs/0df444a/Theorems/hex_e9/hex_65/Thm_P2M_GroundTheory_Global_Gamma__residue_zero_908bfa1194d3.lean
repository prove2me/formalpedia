-- Prove2me | Theorems.hex_e9.hex_65.Thm_P2M_GroundTheory_Global_Gamma__residue_zero_908bfa1194d3
-- name    : P2M_GroundTheory_Global_Gamma__residue_zero_908bfa1194d3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:02.398628+00:00
-- url     : https://prove2.me/theorems/e965f088-8c5b-5796-9b35-85ac24d01e3e
-- title:
--   P2 M Ground Theory Global Gamma  residue zero 908bfa1194d3: P2 M Ground Theory Global Gamma  residue zero 908bfa1194d3
-- statement:
--   The P2 M Ground Theory Global Gamma  residue zero 908bfa1194d3 construction uses the P2 M Ground Theory Global Gamma  residue zero 908bfa1194d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/ClassNumberFormula.lean#L12-L22

import Mathlib
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField InfinitePlace NumberField.Units Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section

theorem P2M_GroundTheory_Global_Gamma__residue_zero_908bfa1194d3 : Tendsto (fun s ↦ s * Gammaℂ s) (𝓝[≠] 0) (𝓝 2) := by sorry

alias «GroundTheory».«Global».«Gammaℂ_residue_zero» := P2M_GroundTheory_Global_Gamma__residue_zero_908bfa1194d3
