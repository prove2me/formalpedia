-- Prove2me | Theorems.hex_e9.hex_5c.Thm_ProperEqExtensive_Def28_ppad_small_fixed_point
-- name    : ProperEqExtensive.Def28.ppad_small_fixed_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:51:29.106596+00:00
-- url     : https://prove2.me/theorems/e95c086e-fb18-5362-b440-e90c76e4ebd6
-- title:
--   PL circuits have exact rational fixed points of polynomial bit size
-- statement:
--   Piecewise linear circuits have exact rational fixed points of polynomially bounded bit size.
--
--   Let $f:[0,1]^n\to[0,1]^n$ be computed by a piecewise linear arithmetic circuit with $m$ gates (gates $+,-,\max,\min$, rational constants, and multiplications in which one operand is a constant gate). Suppose every rational constant $q$ of the circuit has denominator dividing $D\ge 1$ and numerator of absolute value at most $M\ge 1$. Put
--
--   $$
--   B=(2M)^{m+2}D^{m+2},\qquad N=n!\,\bigl(B^{\,n+2}\bigr)^{n}.
--   $$
--
--   Then there is $x\in\mathbb Q^n\cap[0,1]^n$ with
--
--   $$
--   f(x)=x\quad\text{exactly},
--   $$
--
--   such that every coordinate $x_k$, written in lowest terms, has numerator and denominator of absolute value at most $N$.
--
--   Since $\log N=O\bigl(n\log n+n^2 m(\log M+\log D)\bigr)$, the fixed point has bit size polynomial in the size of the circuit. This is the claim in the remark after Definition 2.8 of the source that "piecewise linearity guarantees the existence of an efficiently-representable exact fixed point [Etessami and Yannakakis 2007]". It is what makes the exact fixed point a valid polynomial-size solution of the PPAD search problem.
--
--   **Formalization Note** Circuits, `Circuit.IsPL`, `Circuit.MapsCube`, `Circuit.toFun` and `cube` come from the platform definition `ProperEqExtensive_Circuit`. A common denominator $D$ of the constants (for instance the product of their denominators) is passed as a parameter.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 2.2.1, p. 6 (PDF p. 8): sentence after Definition 2.8 ('piecewise linearity guarantees the existence of an efficiently-representable exact fixed point Etessami and Yannakakis [2007] in the latter case').

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

namespace ProperEqExtensive.Def28

open ProperEqExtensive

theorem ppad_small_fixed_point (C : Circuit) (n : ℕ) (hS : C.HasShape n n) (hPL : C.IsPL)
    (hM : C.MapsCube n n) (D M : ℕ) (hD : 0 < D) (hM1 : 1 ≤ M)
    (hDq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.den ∣ D)
    (hMq : ∀ q : ℚ, Gate.const q ∈ C.gates → q.num.natAbs ≤ M) :
    ∃ x : Fin n → ℚ, (fun k => (x k : ℝ)) ∈ cube n ∧
      C.toFun n (fun k => (x k : ℝ)) = (fun k => (x k : ℝ)) ∧
      ∀ k, (x k).num.natAbs ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n ∧
        (x k).den ≤ n.factorial *
          (((2 * M) ^ (C.gates.length + 2) * D ^ (C.gates.length + 2)) ^ (n + 2)) ^ n := by
  sorry

end ProperEqExtensive.Def28
