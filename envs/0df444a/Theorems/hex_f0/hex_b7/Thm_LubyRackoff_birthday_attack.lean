-- Prove2me | Theorems.hex_f0.hex_b7.Thm_LubyRackoff_birthday_attack
-- name    : LubyRackoff.birthday_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:49:49.654079+00:00
-- url     : https://prove2.me/theorems/f0b745b5-2ad2-5990-bc4f-2be142e7e36a
-- title:
--   The birthday bound for three rounds is tight
-- statement:
--   If $N=|G|\ge 8$ and $q(q-1)\le N$, some distinguisher making at most $q$ forward queries satisfies
--   $$\mathrm{Adv}^{\mathrm{prp}}_{\Psi_3}(D)\ge\frac{q(q-1)}{4N}.$$
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

namespace LubyRackoff

/-- The `q²/N` bound for three rounds is tight up to a constant: if `N ≥ 8` and
`q(q-1) ≤ N`, some `q`-query distinguisher has advantage at least `q(q-1)/(4N)`. -/
theorem birthday_attack {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (q : ℕ)
    (hN : 8 ≤ Fintype.card G) (hq : q * (q - 1) ≤ Fintype.card G) :
    ∃ D : Dist (G × G) (G × G), D.QueryBounded q ∧
      (q : ℝ) * (q - 1) / (4 * Fintype.card G) ≤ prpAdv 3 D := by
  sorry

end LubyRackoff
