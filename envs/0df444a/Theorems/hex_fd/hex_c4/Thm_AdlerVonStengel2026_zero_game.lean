-- Prove2me | Theorems.hex_fd.hex_c4.Thm_AdlerVonStengel2026_zero_game
-- name    : AdlerVonStengel2026.zero_game
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-04T07:39:39.195399+00:00
-- url     : https://prove2.me/theorems/fdc43530-ebb6-5d98-b91d-7a58ea224285
-- title:
--   Theorem 4: the zero-value game G_M
-- statement:
--   Let $M>0$ satisfy the assumption on $M$ for $G_M$ (some solution of the Dantzig system has coordinate sum at most $M$ if one exists; otherwise some Farkas certificate $u$ with $d^\top u=-1$ has coordinate sum at most $M$). Then $G_M$ has value $0$, and for every column equilibrium $(p,t)$: if $t>0$ the two blocks of $p/t$ are optimal for $(D)$ and $(P)$; if $t=0$, $p$ is a Farkas certificate and either $b^\top y<0$ and $(P)$ is infeasible or $c^\top x>0$ and $(D)$ is infeasible, where $p=(y,x)$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Section 5, Theorem 4

import Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
import Mathlib

namespace AdlerVonStengel2026

open Matrix

theorem zero_game {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (hM : 0 < M) (hB : GoodBound A b c M) :
    IsValue (Gmat A b c M) 0 ∧
    ∀ a, IsColEq (Gmat A b c M) a →
      (0 < a none →
        IsOptD A b c (fun i => a (some (Sum.inl i)) / a none) ∧
          IsOptP A b c (fun j => a (some (Sum.inr j)) / a none)) ∧
      (a none = 0 →
        IsFarkas A b c (a ∘ some) ∧
          ((b ⬝ᵥ (fun i => a (some (Sum.inl i))) < 0 ∧ ¬ ∃ x, PFeas A b x) ∨
            (0 < c ⬝ᵥ (fun j => a (some (Sum.inr j))) ∧ ¬ ∃ y, DFeas A c y))) := by sorry

end AdlerVonStengel2026
