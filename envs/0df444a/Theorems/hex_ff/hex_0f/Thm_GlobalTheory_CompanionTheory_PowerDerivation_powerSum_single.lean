-- Prove2me | Theorems.hex_ff.hex_0f.Thm_GlobalTheory_CompanionTheory_PowerDerivation_powerSum_single
-- name    : GlobalTheory.CompanionTheory.PowerDerivation.powerSum_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:19:55.988637+00:00
-- url     : https://prove2.me/theorems/ff0f3abd-5d8c-4a43-87b1-d1a1fab8faaa
-- title:
--   Power Derivation: power Sum single
-- statement:
--   The Power Derivation construction uses the power Sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MultiplicativeDerivationRank.lean#L122-L130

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
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]

theorem GlobalTheory.CompanionTheory.PowerDerivation.powerSum_single (D : Derivation k R R) (z : R) (p : ℕ) (i : Fin p)
    (x : LinearMap.ker (D : R →ₗ[k] R)) :
    powerSum D z p (Pi.single i x) = (x : R) * z ^ (i : ℕ) := by sorry
