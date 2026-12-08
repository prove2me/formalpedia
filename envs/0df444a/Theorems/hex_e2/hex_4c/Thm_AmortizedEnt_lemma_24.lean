-- Prove2me | Theorems.hex_e2.hex_4c.Thm_AmortizedEnt_lemma_24
-- name    : AmortizedEnt.lemma_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:48.529232+00:00
-- url     : https://prove2.me/theorems/e24c0e9f-63c8-502c-b402-df0c80646907
-- title:
--   Lemma 24 — $E(A;BX)$ of a classical–quantum state is the average of $E(A;B)_{\rho^x}$
-- statement:
--   Let $E$ be either $E_R$ or $R$. For a probability distribution $p_X$ on a finite set and states $\rho^x_{AB}$, the classical–quantum state $\rho_{XAB}=\sum_xp_X(x)|x\rangle\langle x|_X\otimes\rho^x_{AB}$ satisfies
--   $$E(A;BX)_\rho=\sum_xp_X(x)\,E(A;B)_{\rho^x},$$
--   the flag $X$ being held with $B$ (cut $A:BX$).
--
--   Differences from the source:
--   - encoding: "E refers to either E_R or R" → a hypothesis E = relEntEnt ∨ E = rains; reason: one statement covering both measures
--   - encoding: values in [0, +∞] (entanglement quantities, capacities) → EReal; reason: Lean convention; the same values
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Lemma 24, p. 27 (PDF p. 27)

import Mathlib
import Definitions.hex_3c.hex_bf.Def_AmortizedEnt_EntMeasure

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Lemma 24** (arXiv:1707.07721v3, p. 27, Eqs. (A.12)–(A.13)). For `E` the relative entropy of
entanglement or the Rains relative entropy and a classical–quantum state
`ρ_{XAB} = ∑_x p_X(x)|x⟩⟨x|_X ⊗ ρ^x_{AB}` (the flag `X` on Bob's side, cut `A : BX`),
`E(A;BX)_ρ = ∑_x p_X(x) E(A;B)_{ρ^x}`. -/
theorem lemma_24 {X A B : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : BipFun) (hE : E = relEntEnt ∨ E = rains)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (ρx : X → Matrix (A × B) (A × B) ℂ) (hρx : ∀ x, WildeQIT.IsDensityOperator (ρx x)) :
    E.val (Matrix.of fun (r s : A × (B × X)) =>
        if r.2.2 = s.2.2 then (p r.2.2 : ℂ) * ρx r.2.2 (r.1, r.2.1) (s.1, s.2.1) else 0) =
      ∑ x, (p x : EReal) * E.val (ρx x) := by sorry

end AmortizedEnt
