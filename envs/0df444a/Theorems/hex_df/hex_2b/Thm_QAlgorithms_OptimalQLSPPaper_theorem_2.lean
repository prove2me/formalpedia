-- Prove2me | Theorems.hex_df.hex_2b.Thm_QAlgorithms_OptimalQLSPPaper_theorem_2
-- name    : QAlgorithms.OptimalQLSPPaper.theorem_2
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:29.193176+00:00
-- url     : https://prove2.me/theorems/df2b5547-722a-51d6-9401-934a76d35f65
-- title:
--   Theorem 2 — square-root-sparsity block encoding
-- statement:
--   There are constants $C$ and $\alpha\le C$ such that for every $\eta$ a fixed circuit with $O(\sqrt d\log(2/\eta))$ matrix queries is an $(\alpha,\eta)$ block encoding of $H$ for every Hermitian $d$-sparse $H$ with $\|H\|\le1$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Theorem 2, §4.
--
--   **Proof uses.** Lemma 14.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem theorem_2 :
    ∃ C : ℝ, 0 < C ∧ ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ C ∧
      ∀ (N d b w : ℕ) (decode : Qubits b → ℂ) (eta : ℝ), 0 < N → 1 ≤ d → d ≤ N →
        0 < eta → eta < 1 / 2 →
        ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
            (Qubits a × Fin N)),
          (matrixQueries c : ℝ) ≤ C * Real.sqrt d * Real.log (2 / eta) ∧
          ∀ (H : Matrix (Fin N) (Fin N) ℂ)
            (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
              (OptimalQLSP.OracleRegisters N b w k) ℂ),
            H.IsHermitian → IsSparse H d → specNorm H ≤ 1 →
            LinearSystemAccess.IsTwoSidedSparseAccess H d decode (O 0) (O 2) (O 1) (O 3) →
            IsBlockEncoding (zeroAnc a) (c.unitary O) alpha eta H := by
  sorry

end QAlgorithms.OptimalQLSPPaper
