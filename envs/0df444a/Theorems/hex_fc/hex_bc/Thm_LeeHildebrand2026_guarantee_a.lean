-- Prove2me | Theorems.hex_fc.hex_bc.Thm_LeeHildebrand2026_guarantee_a
-- name    : LeeHildebrand2026.guarantee_a
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:24:03.942065+00:00
-- url     : https://prove2.me/theorems/fcbcd142-5be6-52a2-ba66-6820ea254409
-- title:
--   Guarantee (a): returned profiles are Nash equilibria
-- statement:
--   If (x, y) is an equilibrium of the sampled game and every unsampled strategy of each player earns strictly less than the equilibrium payoff against the opponent's strategy (subproblem I is empty), then (x, y) is a Nash equilibrium of the original game.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 3, Proposition prop:guarantee (a)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem guarantee_a {m n : ℕ} (A B : Fin m → Fin n → ℝ) (S₁ : Finset (Fin m)) (S₂ : Finset (Fin n)) (x : Fin m → ℝ) (y : Fin n → ℝ)
    (h : IsSampledNash A B S₁ S₂ x y)
    (h₁ : ∀ i, i ∉ S₁ → rowPay A i y < payoff A x y)
    (h₂ : ∀ j, j ∉ S₂ → rowPay (fun j i => B i j) j x < payoff B x y) :
    IsNash A B x y := by sorry

end LeeHildebrand2026
