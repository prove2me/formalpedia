-- Prove2me | Theorems.hex_f2.hex_75.Thm_FourCubes_Recovery_cubic_content
-- name    : FourCubes.Recovery.cubic_content
-- status  : Proved
-- author  : @mandolin
-- created : 2026-12-11T19:24:53.189779+00:00
-- url     : https://prove2.me/theorems/f275d9fc-ff6e-5954-86f1-131120448b2d
-- title:
--   Exact content of the auxiliary cubic
-- statement:
--   Let $v=(a,b,c)\in\mathbb Z^3$ with $\gcd(a,b,c)=1$, $h=a-b>0$ and $3\nmid h$. For the auxiliary cubic $F(v)$ and the three gcd factors $d_1,d_2,d_3$ defined in the CommonFactor module, $$\operatorname{content}(F(v))=d_1d_2d_3.$$ Moreover all three pairs $(d_1,d_2),(d_1,d_3),(d_2,d_3)$ are coprime. This gives the full integer common factor and enables simultaneous congruence reconstruction.
--
--   Source: Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1. Human-directed research and AI-assisted Lean development (ChatGPT/Codex); source code Apache-2.0. See the cited fixed repository snapshot. No claim of human peer review or minimality is made here.
-- source:
--   Wang Mite, A Complete Integer Polynomial Parametrization of the Four-Cube Equation, v1.2, https://hexagonmath.org/2612.00824v1; Section 3, Common factor theorem; https://github.com/mandolin/mandolin-maths-four-cubes-lean/blob/654c1e2b3b4821971a741781142a89a53731413a/FourCubes/CommonFactor.lean#L316-L380

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_14.hex_af.Def_FourCubes_Forward
import Definitions.hex_3f.hex_47.Def_FourCubes_CommonFactor

set_option autoImplicit false

open FourCubes
open FourCubes.Recovery

theorem FourCubes.Recovery.cubic_content {v : Triple ℤ} (hprim : igcd3 v.a v.b v.c = 1)
    (hh : 0 < height v) (h3 : ¬ (3 : ℤ) ∣ height v) :
    (cubic v).content = d1 v * d2 v * d3 v ∧
    IsCoprime (d1 v) (d2 v) ∧ IsCoprime (d1 v) (d3 v) ∧ IsCoprime (d2 v) (d3 v) := by sorry
