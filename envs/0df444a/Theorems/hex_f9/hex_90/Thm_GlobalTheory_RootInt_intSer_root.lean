-- Prove2me | Theorems.hex_f9.hex_90.Thm_GlobalTheory_RootInt_intSer_root
-- name    : GlobalTheory.RootInt.intSer_root
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:39:52.546566+00:00
-- url     : https://prove2.me/theorems/f9907b56-349c-5119-b484-5e56e1b32e8d
-- title:
--   Root Int: int Ser root
-- statement:
--   The Root Int construction uses the int Ser root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneRootCoprimePadic.lean#L73-L79

import Mathlib
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_2c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneRootCoprimePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
noncomputable section

theorem GlobalTheory.RootInt.intSer_root : ∀ (p : ℕ) [Fact p.Prime] (N : ℕ), 0 < N → Nat.Coprime N p →
    ∀ s : PowerSeries ℂ_[p], PowerSeries.constantCoeff s = 1 →
      GlobalTheory.EvenTheta.IntSer (s ^ N) → GlobalTheory.EvenTheta.IntSer s := by sorry
