-- Prove2me | Theorems.hex_f3.hex_9c.Thm_GlobalTheory_DZA_OrbSupp_exists_twConj_ne_zero
-- name    : GlobalTheory.DZA.OrbSupp.exists_twConj_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:25:10.934431+00:00
-- url     : https://prove2.me/theorems/f39cb8c5-4761-5073-b709-b15ed3146b5c
-- title:
--   Orb Supp: exists tw Conj ne zero
-- statement:
--   The Orb Supp construction uses the exists tw Conj ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwOrbIdEqZeroOfForall.lean#L10-L17

import Mathlib
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_78.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbIdEqZeroOfForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DZA GlobalTheory.DZA.OrbSupp
open GlobalTheory.BCT
variable {G : Type} [Group G] [TopologicalSpace G]

theorem GlobalTheory.DZA.OrbSupp.exists_twConj_ne_zero (θ : G →* G) (K : Subgroup G) (δ : G) (f : G → ℂ) (h : twOrb θ K δ f ≠ 0) :
    ∃ x, f (x⁻¹ * δ * θ x) ≠ 0 := by sorry
