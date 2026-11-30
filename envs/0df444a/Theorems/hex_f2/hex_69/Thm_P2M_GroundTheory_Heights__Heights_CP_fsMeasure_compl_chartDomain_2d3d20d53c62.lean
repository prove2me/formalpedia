-- Prove2me | Theorems.hex_f2.hex_69.Thm_P2M_GroundTheory_Heights__Heights_CP_fsMeasure_compl_chartDomain_2d3d20d53c62
-- name    : P2M_GroundTheory_Heights__Heights_CP_fsMeasure_compl_chartDomain_2d3d20d53c62
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:20:44.092308+00:00
-- url     : https://prove2.me/theorems/f2691fc0-964c-598f-8eff-49e3b9bc2a94
-- title:
--   P2 M Ground Theory Heights  Heights CP fs Measure compl chart Domain 2d3d20d53c62: P2 M Ground Theory Heights  Heights CP fs Measure compl chart Domain 2d3d20d53c62
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fs Measure compl chart Domain 2d3d20d53c62 construction uses the P2 M Ground Theory Heights  Heights CP fs Measure compl chart Domain 2d3d20d53c62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L69-L74

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fsMeasure_compl_chartDomain_2d3d20d53c62 : fsMeasure N (chartDomain 0)ᶜ = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fsMeasure_compl_chartDomain» := P2M_GroundTheory_Heights__Heights_CP_fsMeasure_compl_chartDomain_2d3d20d53c62
