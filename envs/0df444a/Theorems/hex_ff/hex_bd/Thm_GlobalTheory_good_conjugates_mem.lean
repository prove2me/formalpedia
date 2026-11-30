-- Prove2me | Theorems.hex_ff.hex_bd.Thm_GlobalTheory_good_conjugates_mem
-- name    : GlobalTheory.good_conjugates_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:53:20.562211+00:00
-- url     : https://prove2.me/theorems/ffbdcb8b-80d0-4274-bba3-d3808099302c
-- title:
--   Global Theory: good conjugates mem
-- statement:
--   The Global Theory construction uses the good conjugates mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingMapsIntoGoodExtension.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EmbeddingMapsIntoGoodExtension.lean#L10-L22

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EmbeddingMapsIntoGoodExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory

theorem GlobalTheory.good_conjugates_mem : ∀ (l : ℕ) [Fact l.Prime] (K LL : Loc.FinExt l) (s : ℕ),
    Loc.Good K s LL → ∀ (τ : ↥K.1 →ₐ[ℚ_[l]] Loc.Om l) (x : ↥K.1), τ x ∈ LL.1 := by sorry
