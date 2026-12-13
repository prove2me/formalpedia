-- Prove2me | Theorems.hex_ed.hex_05.Thm_DupuisDecoupling_Decoupling_lemma_I_3
-- name    : DupuisDecoupling.Decoupling.lemma_I_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:11.424037+00:00
-- url     : https://prove2.me/theorems/ed05b03a-cf54-5830-bbb3-744595fd5ba4
-- title:
--   Lemma I.3 — a filter $0\le P^B\le\mathbb I^B$ with $\mathrm{Tr}_B[P^B\cdot\psi^{AB}]=\rho^A$
-- statement:
--   Let $|\psi\rangle^{AB}\in A\otimes B$ (not necessarily normalized) and $\rho^A\in\mathrm{Pos}(A)$ with $\rho^A\le\psi^A=\mathrm{Tr}_B|\psi\rangle\langle\psi|$. Then there is $P^B\in\mathrm{Pos}(B)$ with $P^B\le\mathbb I^B$ and $\mathrm{Tr}_B[P^B\cdot\psi^{AB}]=\rho^A$, where $P\cdot\psi=(\mathbb I\otimes P)\psi(\mathbb I\otimes P)^\dagger$.
--
--   Differences from the source: none.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Lemma I.3, p. xiv

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Lemma I.3** (p. xiv). Let `|ψ⟩^{AB} ∈ A ⊗ B` and `ρ^A ∈ Pos(A)` with `ρ^A ⩽ ψ^A`. Then there
is `P^B ∈ Pos(B)` with `P^B ⩽ I^B` and `Tr_B[P^B · ψ^{AB}] = ρ^A`. -/
theorem lemma_I_3 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ψ : A × B → ℂ) (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef)
    (hle : ρ ≤ QFairEx.ptraceRight (proj ψ)) :
    ∃ P : Matrix B B ℂ, P.PosSemidef ∧ P ≤ 1 ∧
      QFairEx.ptraceRight (((1 : Matrix A A ℂ) ⊗ₖ P) * proj ψ * ((1 : Matrix A A ℂ) ⊗ₖ P)ᴴ) = ρ := by sorry

end DupuisDecoupling.Decoupling
