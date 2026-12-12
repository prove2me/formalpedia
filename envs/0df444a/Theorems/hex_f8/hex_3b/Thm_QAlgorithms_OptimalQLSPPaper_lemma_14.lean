-- Prove2me | Theorems.hex_f8.hex_3b.Thm_QAlgorithms_OptimalQLSPPaper_lemma_14
-- name    : QAlgorithms.OptimalQLSPPaper.lemma_14
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:26.131966+00:00
-- url     : https://prove2.me/theorems/f83b1c5f-73ee-545e-8468-52224b5430fc
-- title:
--   Lemma 14 — block-encoding $A^{-1}$ for well-conditioned sparse $A$
-- statement:
--   For fixed $\kappa$, there are constants $C$ and $\alpha\le C$ such that for every $\eta$ a fixed circuit with $O(\sqrt s\log(2/\eta))$ matrix queries is an $(\alpha,\eta)$ block encoding of $A^{-1}$ for every invertible Hermitian $s$-sparse $A$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Lemma 14, §4.
--
--   **Proof uses.** Theorem 5, block inversion.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem lemma_14 (kappa : ℝ) (hkappa : 1 ≤ kappa) :
    ∃ C : ℝ, 0 < C ∧ ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ C ∧
      ∀ (N s b w : ℕ) (decode : Qubits b → ℂ) (eta : ℝ), 0 < N → 1 ≤ s → s ≤ N →
        0 < eta → eta < 1 / 2 →
        ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
            (Qubits a × Fin N)),
          (matrixQueries c : ℝ) ≤ C * Real.sqrt s * Real.log (2 / eta) ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ)
            (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
              (OptimalQLSP.OracleRegisters N b w k) ℂ),
            IsUnit A → A.IsHermitian → IsSparse A s → specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
            LinearSystemAccess.IsTwoSidedSparseAccess A s decode (O 0) (O 2) (O 1) (O 3) →
            IsBlockEncoding (zeroAnc a) (c.unitary O) alpha eta A⁻¹ := by
  sorry

end QAlgorithms.OptimalQLSPPaper
