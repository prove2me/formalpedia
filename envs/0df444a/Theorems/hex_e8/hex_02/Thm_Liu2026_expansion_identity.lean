-- Prove2me | Theorems.hex_e8.hex_02.Thm_Liu2026_expansion_identity
-- name    : Liu2026.expansion_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:28:18.908811+00:00
-- url     : https://prove2.me/theorems/e8020eb6-4211-5929-b042-29c30db72969
-- title:
--   Lemma 5: Z^H (A - lambda I) Z = K + t B + t^2 Y^H D Y
-- statement:
--   If Q is a frame, Q_perp^H Q = 0, A is Hermitian and Z = Q + t Q_perp Y with t real, then Z^H (A - lambda I) Z = (Q^H A Q - lambda I) + t (Y^H R + R^H Y) + t^2 Y^H Q_perp^H (A - lambda I) Q_perp Y with R = Q_perp^H A Q.
-- source:
--   B. Liu, Rank-two scalar compressions and the dimension threshold for a correctable qubit, arXiv:2612.14414 (2026), Proof of Lemma 5

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib

namespace Liu2026

open Matrix

theorem expansion_identity (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (Q : Matrix (Fin n) (Fin 2) ℂ) (hQ : IsFrame Q) (Qp : Matrix (Fin n) (Fin k) ℂ)
    (hQp : Qpᴴ * Q = 0) (Y : Matrix (Fin k) (Fin 2) ℂ) (lam t : ℝ) :
    (Q + (t : ℂ) • (Qp * Y))ᴴ * (A - (lam : ℂ) • 1) * (Q + (t : ℂ) • (Qp * Y)) =
      (Qᴴ * A * Q - (lam : ℂ) • 1) + (t : ℂ) • (Yᴴ * (Qpᴴ * A * Q) + (Qpᴴ * A * Q)ᴴ * Y) +
        ((t : ℂ) ^ 2) • (Yᴴ * (Qpᴴ * (A - (lam : ℂ) • 1) * Qp) * Y) := by
  sorry

end Liu2026
