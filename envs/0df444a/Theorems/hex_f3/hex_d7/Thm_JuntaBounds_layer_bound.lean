-- Prove2me | Theorems.hex_f3.hex_d7.Thm_JuntaBounds_layer_bound
-- name    : JuntaBounds.layer_bound
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:35:10.984133+00:00
-- url     : https://prove2.me/theorems/f3d7ed23-9a7a-5225-b554-1d2f862b7722
-- title:
--   EXACT lower · Lemma 1.1 · Point mass of a layer
-- statement:
--   For $1\le\ell\le k/2$ and $n\ge M k^2$ the accepting fraction of uniformly random supports is at most $C/\sqrt{1+\ell(k-\ell)/k}$ for every query. Both constants are absolute.
-- source:
--   A Tight Adversary Lower Bound for Learning EXACTℓ Junta (exact_proof-9.pdf), Lemma 1.1

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.layer_bound :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ 1 ≤ M ∧ ∀ k l n : ℕ, 1 ≤ l → 2*l ≤ k →
      M*k^2 ≤ n → ∀ S : Qubits n,
        layerMass n k l S ≤ C / Real.sqrt (1 + (l:ℝ)*((k:ℝ)-l)/k) := by sorry
