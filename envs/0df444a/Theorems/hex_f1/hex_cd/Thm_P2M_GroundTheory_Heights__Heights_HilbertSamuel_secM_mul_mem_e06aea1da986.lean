-- Prove2me | Theorems.hex_f1.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_secM_mul_mem_e06aea1da986
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_secM_mul_mem_e06aea1da986
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:17:31.293703+00:00
-- url     : https://prove2.me/theorems/f1cd34aa-d24c-5b10-a907-dc4b73ce5371
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel sec M mul mem e06aea1da986: P2 M Ground Theory Heights  Heights Hilbert Samuel sec M mul mem e06aea1da986
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel sec M mul mem e06aea1da986 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel sec M mul mem e06aea1da986 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralClosureFinite.lean#L12-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PIntegralClosureFinite.lean#L12-L32

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_3c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsFinite
import Definitions.hex_27.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralClosureFinite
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_secM_mul_mem_e06aea1da986 (y : (Σ k, ι k) → Ω) {d e : K → ℕ} {s t : Ω} (hs : s ∈ secM y d)
    (ht : t ∈ secM y e) : s * t ∈ secM y (d + e) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«secM_mul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_secM_mul_mem_e06aea1da986
