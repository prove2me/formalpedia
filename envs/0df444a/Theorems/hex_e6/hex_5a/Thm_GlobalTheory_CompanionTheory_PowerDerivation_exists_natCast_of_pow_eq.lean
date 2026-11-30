-- Prove2me | Theorems.hex_e6.hex_5a.Thm_GlobalTheory_CompanionTheory_PowerDerivation_exists_natCast_of_pow_eq
-- name    : GlobalTheory.CompanionTheory.PowerDerivation.exists_natCast_of_pow_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:19:46.052959+00:00
-- url     : https://prove2.me/theorems/e65a3f11-7100-4f49-97ca-7184b93ef2dc
-- title:
--   Power Derivation: exists nat Cast of pow eq
-- statement:
--   The Power Derivation construction uses the exists nat Cast of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L8-L38

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PowerDerivation
open Polynomial

theorem GlobalTheory.CompanionTheory.PowerDerivation.exists_natCast_of_pow_eq (k : Type) [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (μ : k) (h : μ ^ p = μ) : ∃ i < p, μ = (i : k) := by sorry
