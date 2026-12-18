-- Prove2me | Theorems.hex_e1.hex_20.Thm_CoupledMinMaxHardness_lemma_E_2
-- name    : CoupledMinMaxHardness.lemma_E_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:02.036119+00:00
-- url     : https://prove2.me/theorems/e12082e1-def5-5d54-85ed-458c5a00acd4
-- title:
--   Lemma E.2 — f(x, y) = xᵀ(Dy + c) is 3√d-Lipschitz and 1-smooth on [0,1]^{2d} when ∥D∥₁, ∥D∥∞ ≤ 1
-- statement:
--   Let $D\in[-1,1]^{d\times d}$ with $\|D\|_1\le1$, $\|D\|_\infty\le1$, and $c\in[-1,1]^d$, and let $f(x,y)=x^\top(Dy+c)$, with $\nabla_xf=Dy+c$ and $\nabla_yf=D^\top x$. Then $f$ is $3\sqrt d$-Lipschitz and $1$-smooth on $[0,1]^{2d}$ (Euclidean norms), and these fields are its gradient.
--
--   Differences from the source:
--   - encoding: f is G-Lipschitz and L-smooth with G = 3√d, L = 1 → MMFun.Promise (3√d) 1 for f with the displayed gradient fields: Lipschitz, smooth, and the fields are the derivative of f on the cube; reason: smoothness is a property of ∇f, which the proof writes out (p. 49)
-- source:
--   arXiv:2411.03248v3, Lemma E.2, p. 49

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_b5.hex_b1.Def_CoupledMinMaxHardness_MatrixNorm
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-- **Lemma E.2** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Lemma E.2,
p. 49). "The function f is G-Lipschitz and L-smooth with G = 3√d and L = 1."

Here (p. 49) `f(x, y) = xᵀ(Dy + c)` for a LinVI instance `D ∈ [−1,1]^{d×d}`, `c ∈ [−1,1]^d` with
`∥D∥₁ ≤ 1` and `∥D∥∞ ≤ 1`; its gradient is `∇ₓf = Dy + c`, `∇_y f = Dᵀx`.

**Formalization Note** The conclusion is the promise `Promise (3√d) 1`: `f` is `3√d`-Lipschitz and
`1`-smooth on `[0,1]^{2d}` (Euclidean), and the displayed fields are its gradient. -/
theorem lemma_E_2 {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (c : Fin d → ℝ)
    (hD : ∀ i j, D i j ∈ Set.Icc (-1 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1)
    (h1 : norm1 D ≤ 1) (hinf : normInf D ≤ 1) :
    ({ f := fun x y => dot x (D *ᵥ y + c)
       gx := fun _ y => D *ᵥ y + c
       gy := fun x _ => Dᵀ *ᵥ x } : MMFun d).Promise (3 * Real.sqrt d) 1 := by sorry

end CoupledMinMaxHardness
