-- Prove2me | Theorems.hex_f4.hex_fc.Thm_CoupledMinMaxHardness_theorem_C_4
-- name    : CoupledMinMaxHardness.theorem_C_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:14.810495+00:00
-- url     : https://prove2.me/theorems/f4fc669e-c250-58b9-ba3a-321550a01a98
-- title:
--   Theorem C.4 — a jointly convex instance with a point solving LocalMinMax for all ϵ, δ > 0 but violating the joint VI by a constant
-- statement:
--   There are a dimension $d$, a payoff $f$ that is $G$-Lipschitz and $L$-smooth with gradient $(\nabla_xf,\nabla_yf)$ on $[0,1]^{2d}$ for some $G,L$, and a jointly convex constraint function $g$ (a maximum of affine pieces with values in $[-1,1]$, nonempty $K$), and a point $(x^\star,y^\star)$, such that (i) $(x^\star,y^\star)$ is an $(\epsilon,\delta,0)$-solution to LocalMinMax for every $\epsilon>0$ and $\delta>0$, and (ii) for some constant $\bar\beta>0$ there is $(x',y')\in K$ with $(\nabla_xf(x^\star,y^\star),-\nabla_yf(x^\star,y^\star))^\top(x'-x^\star,y'-y^\star)<-\bar\beta$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2411.03248v3, Theorem C.4, pp. 30-31

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry
import Definitions.hex_11.hex_06.Def_CoupledMinMaxHardness_MinMax

set_option autoImplicit false

namespace CoupledMinMaxHardness

/-- **Theorem C.4** (Bernasconi, Castiglioni, Celli and Farina, arXiv:2411.03248v3, Theorem C.4,
pp. 30-31). "There exists a payoff function f and a jointly convex constraint function g such that:
i) there exists a point (x⋆, y⋆) which is a solution to LocalMinMax for any ϵ > 0 and δ > 0,
ii) (x⋆, y⋆) is not a β̄-approximate solution of the associated VI even for a constant β̄, i.e.,
there exists a pair (x′, y′) ∈ K such that
(∇ₓf(x⋆, y⋆), −∇_y f(x⋆, y⋆))ᵀ(x′ − x⋆, y′ − y⋆) < −β̄."

**Formalization Note** `f` is a `G`-Lipschitz, `L`-smooth payoff with gradient `(∇ₓf, ∇_y f)` for
some `G, L`, and `g` is jointly convex (a maximum of affine pieces, values in `[−1, 1]`) with
nonempty `K`; the LocalMinMax solution has `ν = 0`. "Constant β̄" is a fixed `β̄ > 0`. -/
theorem theorem_C_4 :
    ∃ (d : ℕ) (M : MMFun d) (g : List (BPiece d)) (G L : ℝ),
      M.Promise G L ∧ ConstraintOK g ∧ IsJointlyConvex g g ∧ (JointSet g).Nonempty ∧
      ∃ x y : Fin d → ℝ,
        (∀ ε > 0, ∀ δ > 0, IsLocalSol M g g ε δ 0 x y) ∧
        ∃ βbar > 0, ∃ p ∈ JointSet g, M.pseudoPair x y p.1 p.2 < -βbar := by sorry

end CoupledMinMaxHardness
