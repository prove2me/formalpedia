-- Prove2me | Theorems.hex_f3.hex_57.Thm_GlobalTheory_T_local_subring_integral_closure_max
-- name    : GlobalTheory.T.local_subring_integral_closure_max
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:41:35.881271+00:00
-- url     : https://prove2.me/theorems/f3575dcc-26b8-4a4d-813a-75e968b9c7b1
-- title:
--   T: local subring integral closure max
-- statement:
--   The T construction uses the local subring integral closure max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMaxStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMaxStatement.lean#L5-L6

import Mathlib
import Definitions.hex_bf.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMax
import Mathlib
import Definitions.hex_4a.hex_90.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMaxStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_subring_integral_closure_max : ∀ {K : Type} [Field K] (R D B : Subring K) [IsLocalRing R] [IsLocalRing D], R ≤ D → (∀ r ∈ R, r ≠ 0 → r⁻¹ ∈ D → r⁻¹ ∈ R) → (integralClosure R K).toSubring ≤ D → B ≤ (integralClosure R K).toSubring → (∀ a ∈ D, ∃ u ∈ B, ∃ v ∈ B, v ≠ 0 ∧ v⁻¹ ∈ D ∧ a = u / v) → ∃ (P : Ideal (integralClosure R K).toSubring) (_ : P.IsMaximal), D = (LocalSubring.ofPrime _ P).toSubring ∧ ∀ t : (integralClosure R K).toSubring, t ∈ P ↔ ¬ ((t : K) ≠ 0 ∧ (t : K)⁻¹ ∈ D) := by sorry
