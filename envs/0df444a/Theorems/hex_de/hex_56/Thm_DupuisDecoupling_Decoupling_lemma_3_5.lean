-- Prove2me | Theorems.hex_de.hex_56.Thm_DupuisDecoupling_Decoupling_lemma_3_5
-- name    : DupuisDecoupling.Decoupling.lemma_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:09.751615+00:00
-- url     : https://prove2.me/theorems/de56e96e-e6f6-5cb9-ad94-2e638db567fe
-- title:
--   Lemma 3.5 — $1/|A|\le\mathrm{Tr}[(\xi^{AB})^2]/\mathrm{Tr}[(\xi^B)^2]\le|A|$
-- statement:
--   For every nonzero positive semidefinite $\xi^{AB}$, $\dfrac1{|A|}\le\dfrac{\mathrm{Tr}[(\xi^{AB})^2]}{\mathrm{Tr}[(\xi^B)^2]}\le|A|$, with $\xi^B=\mathrm{Tr}_A\xi^{AB}$.
--
--   Differences from the source:
--   - reading: "any positive semidefinite operator" ξ^{AB} → ξ^{AB} ≠ 0; reason: for ξ = 0 the ratio is 0/0 and undefined; for ξ ≠ 0, Tr[(ξ^B)²] > 0
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 3.5, p. 37

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 3.5** (p. 37). For a nonzero positive semidefinite `ξ^{AB}`,
`1/|A| ⩽ Tr[(ξ^{AB})²] / Tr[(ξ^B)²] ⩽ |A|` (3.12). -/
theorem lemma_3_5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ξ : Matrix (A × B) (A × B) ℂ) (hξ : ξ.PosSemidef) (hξ0 : ξ ≠ 0) :
    1 / (Fintype.card A : ℝ) ≤ (ξ ^ 2).trace.re / ((QFairEx.ptraceLeft ξ) ^ 2).trace.re ∧
      (ξ ^ 2).trace.re / ((QFairEx.ptraceLeft ξ) ^ 2).trace.re ≤ (Fintype.card A : ℝ) := by sorry

end DupuisDecoupling.Decoupling
