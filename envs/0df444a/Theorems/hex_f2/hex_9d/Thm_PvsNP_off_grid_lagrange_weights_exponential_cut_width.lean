-- Prove2me | Theorems.hex_f2.hex_9d.Thm_PvsNP_off_grid_lagrange_weights_exponential_cut_width
-- name    : PvsNP.off_grid_lagrange_weights_exponential_cut_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T21:44:25.828772+00:00
-- url     : https://prove2.me/theorems/f29dcafd-61a4-5dd2-a31a-2263192e94b5
-- title:
--   Off-grid Lagrange weights have exponential width across a binary address cut
-- statement:
--   Let $H$ be a finite additive subgroup of a field $F$, and fix a point $z\notin H$. For an index $x\in H$, let $L_x$ denote its Lagrange basis polynomial on $H$. Map left and right bit strings of lengths $a$ and $b$ injectively into $H$ by $u$ and $v$, respectively, with $b\le a$.
--
--   If the matrix with entries $L_{u(i)+v(j)}(z)$ factors through an intermediate index set $W$, then
--
--   $$
--   |W|\ge 2^b.
--   $$
--
--   In particular, a matrix product that reads the address bits in two consecutive blocks must carry at least this width when applied to the off-grid interpolation weights.
-- source:
--   Classical Cauchy determinant and rank background: Schechter, On the inversion of certain matrices (1959), https://doi.org/10.1090/S0025-5718-1959-0105798-2. The specialization to additive-grid Lagrange weights is the derivation presented here.

import Mathlib

set_option autoImplicit false

theorem PvsNP.off_grid_lagrange_weights_exponential_cut_width {F W : Type} [Field F] [DecidableEq F] [Fintype W] {a b : ℕ}
    (H : AddSubgroup F) [Fintype H] (sizeOrder : b ≤ a)
    (u : (Fin a → Bool) → H) (v : (Fin b → Bool) → H)
    (uInj : Function.Injective u) (vInj : Function.Injective v)
    (z : F) (outside : z ∉ H)
    (left : Matrix (Fin a → Bool) W F) (right : Matrix W (Fin b → Bool) F)
    (factors : ∀ i j, (left * right) i j =
      (Lagrange.basis (Finset.univ : Finset H) (fun x : H => (x : F)) (u i + v j)).eval z) :
    2 ^ b ≤ Fintype.card W := by sorry
