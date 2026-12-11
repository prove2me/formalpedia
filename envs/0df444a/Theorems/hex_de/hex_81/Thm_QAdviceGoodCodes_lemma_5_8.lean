-- Prove2me | Theorems.hex_de.hex_81.Thm_QAdviceGoodCodes_lemma_5_8
-- name    : QAdviceGoodCodes.lemma_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:23.143825+00:00
-- url     : https://prove2.me/theorems/de814b51-4ccf-5976-82b2-b08542b846ba
-- title:
--   Lemma 5.8 (p. 14): normalizing a nearby vector at most doubles the distance
-- statement:
--   Let $|\psi\rangle,|\phi\rangle\in\mathbb C^\iota$ with $\||\psi\rangle\|=1$ and $\||\psi\rangle-|\phi\rangle\|\le\varepsilon<1$. Then $\big\||\psi\rangle-|\phi\rangle/\||\phi\rangle\|\big\|\le2\varepsilon$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.09385v2, Lemma 5.8, p. 14

import Mathlib

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Lemma 5.8** (arXiv:2602.09385v2, p. 14). Let `|ψ⟩, |φ⟩` be vectors with `‖|ψ⟩‖ = 1` and
`‖|ψ⟩ − |φ⟩‖ ≤ ε < 1`. Then `‖|ψ⟩ − |φ⟩/‖|φ⟩‖‖ ≤ 2ε`. -/
theorem lemma_5_8 {ι : Type} [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) (ε : ℝ) (hψ : ‖ψ‖ = 1)
    (hε : ‖ψ - φ‖ ≤ ε) (hε1 : ε < 1) :
    ‖ψ - ((‖φ‖ : ℂ)⁻¹ • φ)‖ ≤ 2 * ε := by sorry

end QAdviceGoodCodes
