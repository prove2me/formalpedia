-- Prove2me | Theorems.hex_f5.hex_cd.Thm_DupuisDecoupling_Decoupling_lemma_3_3
-- name    : DupuisDecoupling.Decoupling.lemma_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:04.593485+00:00
-- url     : https://prove2.me/theorems/f5cd3676-1df9-5ccc-a010-c9fe47f69ff1
-- title:
--   Lemma 3.3 — swap trick $\mathrm{Tr}[MN]=\mathrm{Tr}[(M\otimes N)F]$
-- statement:
--   For $M,N\in L(A)$, $\mathrm{Tr}[MN]=\mathrm{Tr}[(M\otimes N)F]$, where $F$ swaps the two copies of $A$.
--
--   Differences from the source: none.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma 3.3, p. 35

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma 3.3** (Swap trick), p. 35. For `M, N ∈ L(A)`, `Tr[MN] = Tr[(M ⊗ N)F]`, where `F`
swaps the two copies of `A`. -/
theorem lemma_3_3 {A : Type} [Fintype A] [DecidableEq A] (M N : Matrix A A ℂ) :
    (M * N).trace = ((M ⊗ₖ N) * swapOp A).trace := by sorry

end DupuisDecoupling.Decoupling
