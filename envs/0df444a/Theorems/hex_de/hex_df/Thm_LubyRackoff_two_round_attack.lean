-- Prove2me | Theorems.hex_de.hex_df.Thm_LubyRackoff_two_round_attack
-- name    : LubyRackoff.two_round_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:49:49.288716+00:00
-- url     : https://prove2.me/theorems/dedf786e-df36-5fd0-9041-bc4f79d5904d
-- title:
--   Two Feistel rounds are not a PRP
-- statement:
--   If $|G|=N\ge 2$, some distinguisher making at most $2$ forward queries satisfies
--   $$\mathrm{Adv}^{\mathrm{prp}}_{\Psi_2}(D)\ge 1-\frac2N.$$
-- source:
--   Luby–Rackoff, SIAM J. Comput. 17(2) 1988, https://doi.org/10.1137/0217022

import Definitions.hex_f6.hex_f4.Def_LubyRackoff

namespace LubyRackoff

/-- Two rounds do not suffice: some 2-query distinguisher tells the 2-round Feistel
network from a uniform permutation with advantage at least `1 - 2/N`. -/
theorem two_round_attack {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] :
    ∃ D : Dist (G × G) (G × G), D.QueryBounded 2 ∧
      1 - 2 / (Fintype.card G : ℝ) ≤ prpAdv 2 D := by
  sorry

end LubyRackoff
