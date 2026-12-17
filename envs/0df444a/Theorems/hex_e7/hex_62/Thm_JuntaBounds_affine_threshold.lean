-- Prove2me | Theorems.hex_e7.hex_62.Thm_JuntaBounds_affine_threshold
-- name    : JuntaBounds.affine_threshold
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:37:24.278486+00:00
-- url     : https://prove2.me/theorems/e7623b06-9538-5460-8d9c-77f65bc6747b
-- title:
--   Threshold lower · Endpoint term
-- statement:
--   Every successful threshold learner needs $\Omega(k/\sqrt{\ell(k-\ell+1)})$ queries for $n\ge 2k$. This bound captures the increased cost near either endpoint.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), §8.3, Eq. (45)

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.affine_threshold :
    ∃ c : ℝ, 0 < c ∧ ∀ k l n T : ℕ, 1 ≤ l → l ≤ k → 2*k ≤ n →
      learns n k l T → c * ((k:ℝ) / Real.sqrt ((l:ℝ)*((k:ℝ)-l+1))) ≤ (T:ℝ) := by sorry
