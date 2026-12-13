-- Prove2me | Theorems.hex_fc.hex_e3.Thm_JezernikReineke2026_remark_3_6_legendre
-- name    : JezernikReineke2026.remark_3_6_legendre
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T14:59:07.099565+00:00
-- url     : https://prove2.me/theorems/fce38695-5371-5b9b-991f-88813f3bca8c
-- title:
--   Remark 3.6: Legendre's theorem gives a convergent
-- statement:
--   For real xi, d >= 1 and C < 1/2: if d {xi d} <= C then floor(xi d)/d is a convergent of the continued fraction of xi.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.3, Remark 3.6, footnote

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem remark_3_6_legendre (ξ C : ℝ) (hC : C < 1 / 2) (d : ℕ) (hd : 1 ≤ d)
    (h : (d : ℝ) * Int.fract (ξ * d) ≤ C) :
    ∃ m, ((⌊ξ * d⌋ : ℚ) / d) = Real.convergent ξ m := by
  sorry

end JezernikReineke2026
