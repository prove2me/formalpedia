-- Prove2me | Theorems.hex_eb.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4
-- name    : P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:00.530367+00:00
-- url     : https://prove2.me/theorems/ebb43182-01ef-53d8-951d-1aad6061007f
-- title:
--   P2 M Ground Theory Heights  Heights CP linear Poly mem sections degree one 44d6f356f7b4: P2 M Ground Theory Heights  Heights CP linear Poly mem sections degree one 44d6f356f7b4
-- statement:
--   The P2 M Ground Theory Heights  Heights CP linear Poly mem sections degree one 44d6f356f7b4 construction uses the P2 M Ground Theory Heights  Heights CP linear Poly mem sections degree one 44d6f356f7b4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L107-L109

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

theorem P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4 (ℓ : (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ) : linearPoly ℓ ∈ H0 N 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«linearPoly_mem_sections_degree_one» := P2M_GroundTheory_Heights__Heights_CP_linearPoly_mem_sections_degree_one_44d6f356f7b4
