-- Prove2me | Theorems.hex_f4.hex_dc.Thm_QAlgorithms_OptimalQLSPPaper_theorem_4_hermitian
-- name    : QAlgorithms.OptimalQLSPPaper.theorem_4_hermitian
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T23:06:07.805908+00:00
-- url     : https://prove2.me/theorems/f4dc8a1b-0c8e-5e29-888f-9938744c4395
-- title:
--   Theorem 4 — upper bound $O(\kappa\sqrt d\log(1/\epsilon))$ (Hermitian instances)
-- statement:
--   The Hermitian-restricted QLSP query complexity is at most $C\kappa\sqrt d\log(2/\epsilon)$ for all $d\ge1$, $\kappa\ge1$, $0<\epsilon<1$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Theorem 4, §2.
--
--   **Differences from the source.** Stated for Hermitian instances; the general Theorem 4 follows with the Hermitian reduction milestone.
--
--   **Proof uses.** Theorem 5, Theorem 6.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_c4.hex_ad.Def_QAlgorithms_OptimalQLSPPaper_QueryInterfaces

open scoped Matrix ComplexConjugate ENNReal ComplexOrder

namespace QAlgorithms.OptimalQLSPPaper

open QAlgorithms

theorem theorem_4_hermitian :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (kappa eps : ℝ), 1 ≤ d → 1 ≤ kappa → 0 < eps → eps < 1 →
      hermitianQueryComplexity d kappa eps ≤
        ENNReal.ofReal (C * kappa * Real.sqrt d * Real.log (2 / eps)) := by
  sorry

end QAlgorithms.OptimalQLSPPaper
