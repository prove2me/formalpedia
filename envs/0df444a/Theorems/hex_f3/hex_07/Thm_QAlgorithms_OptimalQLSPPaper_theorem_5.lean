-- Prove2me | Theorems.hex_f3.hex_07.Thm_QAlgorithms_OptimalQLSPPaper_theorem_5
-- name    : QAlgorithms.OptimalQLSPPaper.theorem_5
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:26.135482+00:00
-- url     : https://prove2.me/theorems/f3071b9d-1082-5b98-863e-d40c96871037
-- title:
--   Theorem 5 — exact $O(1)$-query block encoding of $M$
-- statement:
--   There is an absolute constant $C$ such that for every dimension and entry encoding there is one oracle circuit with at most $C$ matrix queries that, for every invertible Hermitian $d$-sparse $A$ with $\|A\|\le1$, $\|A^{-1}\|\le\kappa$ and every compatible two-sided sparse access, is an exact $(1,0)$ block encoding of a matrix $M$ with $\|M\|\le1$, $\|M^{-1}\|\le5\kappa\sqrt d$, bottom-right block of $M^{-1}$ equal to $\sqrt d\,A^{-1}$, and recovery probability at least $1/3$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Theorem 5, §2.3.
--
--   **Differences from the source.** The circuit is chosen before the hidden matrix and oracles, as in the frozen model. Hermitian $A$ as in §2.
--
--   **Proof uses.** Lemma 8 and Proposition 9.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem theorem_5 :
    ∃ C : ℕ, ∀ (N d b w : ℕ) (decode : Qubits b → ℂ), 0 < N → 1 ≤ d → d ≤ N →
      ∃ (a : ℕ) (c : FiniteOracleCircuit (OptimalQLSP.OracleRegisters N b w) (fun _ => true)
          (Qubits a × (Fin N × Fin N ⊕ Fin N))),
        matrixQueries c ≤ C ∧
        ∀ (A : Matrix (Fin N) (Fin N) ℂ) (kappa : ℝ)
          (O : (k : Fin 5) → Matrix (OptimalQLSP.OracleRegisters N b w k)
            (OptimalQLSP.OracleRegisters N b w k) ℂ),
          IsUnit A → A.IsHermitian → IsSparse A d → specNorm A ≤ 1 → specNorm A⁻¹ ≤ kappa →
          LinearSystemAccess.IsTwoSidedSparseAccess A d decode (O 0) (O 2) (O 1) (O 3) →
          ∃ M : Matrix (Fin N × Fin N ⊕ Fin N) (Fin N × Fin N ⊕ Fin N) ℂ,
            IsBlockEncoding (zeroAnc a) (c.unitary O) 1 0 M ∧
            specNorm M ≤ 1 ∧ IsUnit M ∧ specNorm M⁻¹ ≤ 5 * kappa * Real.sqrt d ∧
            M⁻¹.toBlocks₂₂ = (Real.sqrt d : ℂ) • A⁻¹ ∧
            ∀ bvec : Fin N → ℂ, bvec ≠ 0 →
              let v := M⁻¹ *ᵥ Sum.elim (0 : Fin N × Fin N → ℂ) bvec
              (1 / 3 : ℝ) * ∑ p, ‖v p‖ ^ 2 ≤ ∑ i, ‖v (Sum.inr i)‖ ^ 2 := by
  sorry

end QAlgorithms.OptimalQLSPPaper
