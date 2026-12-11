-- Prove2me | Theorems.hex_ed.hex_75.Thm_FourCubes_formula_of_recovered_cubic
-- name    : FourCubes.formula_of_recovered_cubic
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:30:17.166862+00:00
-- url     : https://prove2.me/theorems/ed755795-0e35-545d-81cd-6f718ae7ff28
-- title:
--   Cancellation of the recovered common factor
-- statement:
--   Let $G:\mathbb Z^{11}\to\mathbb Z^4$ denote the concrete map formula in the linked definition module, with integer parameters $(u,v,n,r_1,s_1,r_2,s_2,r_3,s_3,t,k)$ as in equations (1)–(2) of the preprint. All eleven inputs are unrestricted. Let $p$ be a parameter tuple, $q$ an integer quadruple, $D$ the product of its three parameter norms, and $R$ its recovery vector. If $D\ne0$ and $F(R)=Dq$ for the defined auxiliary cubic $F$, then $G(p)=kq$. This connects the integer lift to exact coordinate recovery.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 5; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Forward.lean#L423-L434

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward

set_option autoImplicit false

open FourCubes

theorem FourCubes.formula_of_recovered_cubic (p : Parameters ℤ) (q : Quadruple ℤ)
    (hD : p.D ≠ 0) (h : cubic (recoveryVector p) = q.scale p.D) :
    formula p = q.scale p.k := by sorry
