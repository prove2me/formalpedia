-- Prove2me | solution 1 for PythHydra.phi_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T07:17:55.07597+00:00
-- url     : https://prove2.me/submissions/09f785ec-236f-45ec-b099-ca815804328a

-- Sol generated from Geometry/PythagoreanHydra/HydraGame.lean
import Mathlib
import Definitions.hex_82.hex_91.Def_Geometry_PythagoreanHydra_HydraGame
import Theorems.hex_f6.hex_e0.Thm_PythHydra_phi_succ
import Theorems.hex_0e.hex_29.Thm_PythHydra_phi_zero

/-!
# The abstract hydra game underlying the Pythagorean Hydra

A *hydra* is a finite multiset of heads, each head carrying a natural number *level*.
Hercules chops one head; the hydra regrows an arbitrary finite multiset of new heads,
each of *strictly smaller* level.  In the Pythagorean Hydra of
`Catalog/Geometry/PythagoreanHydra/PythagoreanHydra.lean` the heads are primitive
Pythagorean triples and the regrown heads are Berggren ancestors of the chopped one, so
the level of a head is (a monotone function of) its position in the Berggren tree.

Two regimes are analysed here.

* **Bounded branching** (`HydraStep k`): at most `k` heads regrow.  The potential
  `Phi k H = ∑_{x ∈ H} (1 + k + ⋯ + k^x)` drops by *at least one* at every move
  (`hydraStep_Phi_succ_le`), and there is a strategy realising a drop of *exactly*
  one at every move (`exists_maximal_play`).  Hence the length of the longest play is
  **exactly** `Phi k H` (`longest_play_eq`), an explicit elementary function of the
  initial hydra: `Phi k H ≤ card H * (k+1)^(maxlevel+1)`.  This is the *calibration*
  result: the game is `ω^ω`-style, provably terminating by an explicit primitive
  recursive bound, and therefore has none of the proof-theoretic strength of the
  Kirby–Paris hydra (whose length function majorises every provably total function
  of Peano Arithmetic).

* **Unbounded branching** (`HydraStepU`): arbitrarily many heads may regrow.  Every
  play still terminates (`no_infinite_playU`, via the Dershowitz–Manna order), but the
  length is no longer bounded by any function of the initial hydra alone
  (`unbounded_play_length`), so the game's ordinal is genuinely `> ω`.
-/

open PythHydra

open Multiset

/-! ### The potential function -/













/-! ### The game with bounded branching -/








/-! ### The bound is sharp -/





/-! ### The game with unbounded branching -/








open PythHydra in
theorem solution(k n : ℕ) : phi k n ≤ (k + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [phi_succ]
    calc 1 + k * phi k m ≤ 1 + k * (k + 1) ^ (m + 1) := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left k ih) 1
      _ ≤ (k + 1) ^ (m + 2) := by
          have h1 : (1 : ℕ) ≤ (k + 1) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
          have : (k + 1) ^ (m + 2) = k * (k + 1) ^ (m + 1) + (k + 1) ^ (m + 1) := by
            ring
          omega
