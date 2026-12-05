-- Prove2me | Theorems.hex_ee.hex_8e.Thm_GlobalTheory_CompanionTheory_UnrCM_nontrivial_infinitePlace
-- name    : GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:40:57.460512+00:00
-- url     : https://prove2.me/theorems/ee8e2f32-3583-5a04-ba58-7a6a0b90506a
-- title:
--   Unr CM: nontrivial infinite Place
-- statement:
--   The Unr CM construction uses the nontrivial infinite Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NontrivialInfinitePlaceOfUnramified.lean#L49-L51

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_16.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NontrivialInfinitePlaceOfUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrCM

theorem GlobalTheory.CompanionTheory.UnrCM.nontrivial_infinitePlace :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → Nontrivial (InfinitePlace E) := by sorry
