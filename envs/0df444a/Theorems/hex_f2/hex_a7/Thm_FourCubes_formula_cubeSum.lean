-- Prove2me | Theorems.hex_f2.hex_a7.Thm_FourCubes_formula_cubeSum
-- name    : FourCubes.formula_cubeSum
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:28:35.174315+00:00
-- url     : https://prove2.me/theorems/f2a7173d-943d-520a-b11f-d11fd2665a32
-- title:
--   Soundness of the eleven-parameter four-cube map
-- statement:
--   Let $G:\mathbb Z^{11}\to\mathbb Z^4$ denote the concrete map formula in the linked definition module, with integer parameters $(u,v,n,r_1,s_1,r_2,s_2,r_3,s_3,t,k)$ as in equations (1)–(2) of the preprint. All eleven inputs are unrestricted. Every value $G(p)=(x,y,z,w)$ satisfies $$x^3+y^3+z^3+w^3=0.$$ This holds also when norm factors vanish or $k=0$. It is the soundness half of the finite polynomial cover.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 1; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/Forward.lean#L412-L420

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward

set_option autoImplicit false

open FourCubes

theorem FourCubes.formula_cubeSum (p : Parameters ℤ) : (formula p).cubeSum = 0 := by sorry
