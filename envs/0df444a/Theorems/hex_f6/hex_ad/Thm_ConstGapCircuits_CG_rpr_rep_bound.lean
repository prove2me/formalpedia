-- Prove2me | Theorems.hex_f6.hex_ad.Thm_ConstGapCircuits_CG_rpr_rep_bound
-- name    : ConstGapCircuits.CG.rpr_rep_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:24:32.662719+00:00
-- url     : https://prove2.me/theorems/f6adfe38-bfc3-534c-8745-4769c48a6378
-- title:
--   Random Pauli rotation bound for a single representation
-- statement:
--   Let $n\ge1$ and $\rho$ a continuous unitary representation of $\mathrm{SU}(2^n)$. Then
--
--   $$\Big\|\mathbb E_{W\sim\nu_{\mathrm{RPR}}}\rho(W)-\Pi(\rho|\mathrm{SU}(2^n))\Big\|\le1-\frac{4^n+16}{16(4^n-1)}.$$
--
--   This is the representation-wise content of Theorem 3.18 of the source, used in eq. (4.6) of the proof of Theorem 4.1.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Theorem 3.18 and eq. (4.6)

import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.rpr_rep_bound (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n)) :
    opNorm (moment (rpr n) ρ - invariantProjector ρ) ≤
      1 - ((4 : ℝ)^n + 16) / (16 * ((4 : ℝ)^n - 1)) := by sorry

end ConstGapCircuits
