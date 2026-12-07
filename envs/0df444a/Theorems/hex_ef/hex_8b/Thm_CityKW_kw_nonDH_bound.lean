-- Prove2me | Theorems.hex_ef.hex_8b.Thm_CityKW_kw_nonDH_bound
-- name    : CityKW.kw_nonDH_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:12.226354+00:00
-- url     : https://prove2.me/theorems/ef8b6f8d-f81d-515a-b1ff-fca61535cccc
-- title:
--   Forging Katz–Wang on a non-DH key: $\Pr \le (q_H+1)/|C|$
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$ and let $(g,h,X,Y)$ not be a Diffie–Hellman tuple. Every forger making at most $q_H$ hash and $q_S$ signing queries wins the simulated game on the public key $(h,X,Y)$ with probability at most $$\frac{q_H+1}{|C|}.$$
-- source:
--   https://cryptology.city

import Definitions.hex_cd.hex_b3.Def_CityKW

open scoped ENNReal
open CryptologyCity

namespace CityKW


/-- **Forging on a non-Diffie–Hellman key.** If `(g, h, X, Y)` is not a Diffie–Hellman tuple,
a forger making at most `qH` hash and `qS` signing queries wins the simulated game on the public
key `(h, X, Y)` with probability at most `(qH + 1)/|C|`. -/
theorem kw_nonDH_bound {G : Type*} [Group G] [DecidableEq G] {M : Type*} [DecidableEq M]
    (g : G) (p : ℕ) [Fact p.Prime] (hg : IsCyclicGroupOfOrder g p) (C : Finset (ZMod p))
    (hC : C.Nonempty) (qH qS : ℕ) (A : KWForger G M p)
    (hA : ∀ h X Y, ∀ P ∈ (A h X Y).support, P.Within qH qS) (h X Y : G)
    (hDH : ¬ IsDHTuple g h X Y p) :
    kwSimGame g p C hC A h X Y true ≤ ((qH + 1 : ℕ) : ℝ≥0∞) / C.card := by sorry

end CityKW
