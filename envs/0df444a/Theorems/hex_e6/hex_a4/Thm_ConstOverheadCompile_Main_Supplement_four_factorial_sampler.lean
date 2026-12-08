-- Prove2me | Theorems.hex_e6.hex_a4.Thm_ConstOverheadCompile_Main_Supplement_four_factorial_sampler
-- name    : ConstOverheadCompile.Main.Supplement.four_factorial_sampler
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-08T03:24:41.003459+00:00
-- url     : https://prove2.me/theorems/e6a4f03e-e297-5595-8601-a7b9f0845e7e
-- title:
--   Linear-size four-factorial sampler circuit for Taylor weights
-- statement:
--   For every K>=1 a Boolean circuit uses O(K log(K+1)) fair input bits and gates. Its success flag reports only values from 0 through K; the probability of success with value k is (eta_K/3)^4 4^k/k!, exactly as in Eq. (96). The explicit eta_K is at least 3/4.
-- source:
--   Supporting theorem for Lemma 12, Appendix C.2.

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels

namespace ConstOverheadCompile.Main.Supplement
open QAlgorithms ConstOverheadCompile.Main
open AppendixModels in
theorem four_factorial_sampler :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K →
      (3 / 4 : ℚ) ≤ samplerEta K ∧
      ∃ (r : ℕ) (c : BoolCircuit r (1 + Nat.clog 2 (K + 1))),
        r ≤ C * K * Nat.clog 2 (K + 1) ∧
        c.size ≤ C * K * Nat.clog 2 (K + 1) ∧
        (∀ x : Qubits r, c.eval x 0 = true → sampleValue K (c.eval x) ≤ K) ∧
        ∀ k : Fin (K + 1),
          (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x) = some k)).card : ℚ) /
            (2 : ℚ) ^ r) = (samplerEta K/3)^4 * (4:ℚ)^k.val/(k.val.factorial:ℚ) := by sorry
end ConstOverheadCompile.Main.Supplement
