-- Prove2me | Theorems.hex_e4.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0
-- name    : P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:32.443132+00:00
-- url     : https://prove2.me/theorems/e4f798f9-5e5b-56fe-885e-0b7c100d6bf7
-- title:
--   P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point mem d36f36a887a0: P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point mem d36f36a887a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point mem d36f36a887a0 construction uses the P2 M Ground Theory Heights  Heights Torsion Equidistribution grid Point mem d36f36a887a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FactorialBounds/PTorsionEquidistribution.lean#L62-L69

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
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
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution

theorem P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0 {n m : ℕ} (hm : 0 < m) (j : Fin n → ℤ) :
    gridPoint n m j ∈ torusTorsion n m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TorsionEquidistribution».«gridPoint_mem» := P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_gridPoint_mem_d36f36a887a0
