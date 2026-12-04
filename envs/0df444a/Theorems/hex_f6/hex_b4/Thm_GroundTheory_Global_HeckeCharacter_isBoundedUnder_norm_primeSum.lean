-- Prove2me | Theorems.hex_f6.hex_b4.Thm_GroundTheory_Global_HeckeCharacter_isBoundedUnder_norm_primeSum
-- name    : GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:09:53.84143+00:00
-- url     : https://prove2.me/theorems/f6b4a0ea-ab1c-5451-9b58-0e297f5a09d2
-- title:
--   Hecke Character: is Bounded Under norm prime Sum
-- statement:
--   The Hecke Character construction uses the is Bounded Under norm prime Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L160-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean#L160-L209

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.isBoundedUnder_norm_primeSum {L₁ : ℂ} (hL₁ : L₁ ≠ 0)
    (hL : Tendsto (fun s : ℝ ↦ χ.LFunction s) (𝓝[>] 1) (𝓝 L₁)) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 1) fun s ↦ ‖χ.primeSum s‖ := by sorry
