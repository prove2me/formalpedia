-- Prove2me | Theorems.hex_f2.hex_4e.Thm_Sawin2026_V4_exists_rightInv_mod
-- name    : Sawin2026.V4.exists_rightInv_mod
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T16:37:15.091196+00:00
-- url     : https://prove2.me/theorems/f24e2faa-6d9d-5009-a5ae-24d2babe3d19
-- title:
--   A saturated basis has a right inverse modulo every prime
-- statement:
--   Let $B\in\mathbb Z^{n\times d}$ be a saturated basis (rows independent over $\mathbb Q$, and every rational combination of the rows that is an integer vector has integer coefficients), and let $\ell$ be a prime. Then there is an integer matrix $C\in\mathbb Z^{d\times n}$ with
--   $$\ell\nmid\det(BC).$$
--   Equivalently the rows of $B$ stay linearly independent modulo $\ell$. This is the local input that lets an index certificate measured at an $\ell$-adic place control $|\det A|_\ell$ in Sawin's reformulation of Theorem C.
-- source:
--   K. Pratt, GRH from A, B, C (note, Dec 2026), https://mathdept.byu.edu/~kpratt/grh_from_abc_high_level_overview.pdf, Section 4, Theorem 4.1 (C); W. Sawin, replies to that note on the GRH Polymath Zulip, channel 'overall structure', topic 'GRH from A, B, C' (Dec 2026); GRHLean.Data.IndexLe (platform definition GRHLeanT372, published from the GRH Lean archive): certificates with entries in embValRing, measured by the norm of ιₚ(det u) for a GRHLean.PadicPlace (definition GRHLeanT016, class PadicPlace: a ring hom ℂ →+* ℂ_[p])

import Definitions.hex_ed.hex_db.Def_Sawin2026_Defs
open Matrix

namespace Sawin2026.V4

theorem exists_rightInv_mod {n d l : ℕ} [Fact l.Prime] (B : Matrix (Fin n) (Fin d) ℤ)
    (hB : IsSaturatedBasis B) :
    ∃ C : Matrix (Fin d) (Fin n) ℤ, ¬ (l : ℤ) ∣ (B * C).det := by sorry

end Sawin2026.V4
