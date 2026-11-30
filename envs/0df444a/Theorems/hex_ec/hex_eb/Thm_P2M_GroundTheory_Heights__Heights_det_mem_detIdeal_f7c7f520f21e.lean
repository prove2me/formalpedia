-- Prove2me | Theorems.hex_ec.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
-- name    : P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:26:45.822592+00:00
-- url     : https://prove2.me/theorems/eceb100b-4ffc-4aa5-a0aa-07f65a66d60f
-- title:
--   P2 M Ground Theory Heights  Heights det mem det Ideal f7c7f520f21e: P2 M Ground Theory Heights  Heights det mem det Ideal f7c7f520f21e
-- statement:
--   The P2 M Ground Theory Heights  Heights det mem det Ideal f7c7f520f21e construction uses the P2 M Ground Theory Heights  Heights det mem det Ideal f7c7f520f21e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean#L17-L19

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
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
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
omit [NumberField K]

theorem P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e {r : ℕ} (E : Submodule (𝓞 K) (Fin r → 𝓞 K)) (v : Fin r → Fin r → 𝓞 K)
    (hv : ∀ i, v i ∈ E) : (Matrix.of v).det ∈ detIdeal E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«det_mem_detIdeal» := P2M_GroundTheory_Heights__Heights_det_mem_detIdeal_f7c7f520f21e
