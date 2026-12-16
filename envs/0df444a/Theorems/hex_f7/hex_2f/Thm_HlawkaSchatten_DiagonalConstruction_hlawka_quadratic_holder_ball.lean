-- Prove2me | Theorems.hex_f7.hex_2f.Thm_HlawkaSchatten_DiagonalConstruction_hlawka_quadratic_holder_ball
-- name    : HlawkaSchatten.DiagonalConstruction.hlawka_quadratic_holder_ball
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T22:11:32.692868+00:00
-- url     : https://prove2.me/theorems/f72f0442-647c-519e-aaf8-ce63ffafe3b4
-- title:
--   Quadratic Hölder budget on a Euclidean ball
-- statement:
--   Let p > 2, 1 ≤ K ≤ cyclicConstant p, and 0 < δ < 1/(2√3). Put H = 1/4 + √3 δ/2 and L = 1/4 − √3 δ/6. Suppose 3(Hʳ + 3Lʳ)^(1−q/2) ≤ H(1/K)^q + (1−H)(2−1/K)^q. Take any nonnegative probability vector w at Euclidean distance at most δ from the uniform four-vector. With q = p/(p−1), r = 2/(2−q) and α = (∑ wᵢʳ)^(1−q/2), the three equal coefficients α are nonnegative and have total at most the cyclic cap at w₀. For every x, the weighted q-power sum of the four Walsh coordinates divided by two is at most α ∑ |xⱼ|^q, with shift zero.
-- source:
--   https://github.com/m66se/mathematical/issues/2256

import Mathlib
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic

set_option autoImplicit false

open HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalConstruction.hlawka_quadratic_holder_ball {p K δ : ℝ} (hp : 2 < p)
    (hK : 1 ≤ K) (hKp : K ≤ cyclicConstant p)
    (hd : 0 < δ) (hd' : δ < 1 / (2 * Real.sqrt 3))
    (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hball : ∑ i, (w i - 1/4)^2 ≤ δ^2) :
    let q := p/(p-1)
    let r := 2/(2-q)
    let H := 1/4 + Real.sqrt 3/2 * δ
    let L := 1/4 - Real.sqrt 3/6 * δ
    3 * (H^r + 3*L^r)^(1-q/2) ≤ H * (1/K)^q + (1-H) * (2-1/K)^q →
    let α := (∑ i, (w i)^r)^(1-q/2)
    0 ≤ α ∧
    3 * α ≤ w 0 * (1 / cyclicConstant p)^q + (1-w 0) * (2 - 1 / cyclicConstant p)^q ∧
    ∀ x : Fin 3 → ℝ,
      let c := ![x 0 + x 1 + x 2, x 0 - x 1 - x 2, -x 0 + x 1 - x 2, -x 0 - x 1 + x 2]
      (∑ i, w i * |c i / 2|^q) ≤ ∑ j, α * |x j|^q := by sorry
