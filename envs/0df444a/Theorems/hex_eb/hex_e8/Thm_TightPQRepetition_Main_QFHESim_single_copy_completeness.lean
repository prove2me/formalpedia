-- Prove2me | Theorems.hex_eb.hex_e8.Thm_TightPQRepetition_Main_QFHESim_single_copy_completeness
-- name    : TightPQRepetition.Main.QFHESim.single_copy_completeness
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:15:40.910612+00:00
-- url     : https://prove2.me/theorems/ebe8c1ae-ace4-5c7d-adf4-400ddb3f285d
-- title:
--   A QPT prover can be run under quantum fully homomorphic encryption
-- statement:
--   Let $V$ be an efficient verifier, $Q$ a valid (classically friendly) quantum fully homomorphic encryption scheme and $P=\{P_\lambda\}$ a QPT strategy whose answers have fixed lengths $a(\lambda,j)$. Then there is a QPT strategy $\hat P$ for the encrypted verifier $\hat V$ whose acceptance behaviour against $\hat V$ agrees with that of $P$ against $V$ up to a negligible error (`SameUpToNegl`). This is the single-copy case of part 2 of Lemma 3.5.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 11, Lemma 3.5, part 2, the single-copy claim; a step of our proof of Lemma 3.5

import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess

namespace TightPQRepetition.Main.QFHESim

open TightPQRepetition.Main

theorem single_copy_completeness (V : Verifier) (hV : V.IsEfficient) (Q : QFHE) (hQ : Q.IsValid)
    (P : ℕ → Strategy) (hP : IsQPT P) (a : ℕ → ℕ → ℕ)
    (ha : ∀ lam, (P lam).HasAnswerLen (a lam)) :
    ∃ Phat : ℕ → Strategy, IsQPT Phat ∧ SameUpToNegl P V Phat (hatV Q.toEncScheme V) := by sorry

end TightPQRepetition.Main.QFHESim
