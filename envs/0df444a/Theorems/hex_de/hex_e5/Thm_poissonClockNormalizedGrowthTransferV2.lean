-- Prove2me | Theorems.hex_de.hex_e5.Thm_poissonClockNormalizedGrowthTransferV2
-- name    : poissonClockNormalizedGrowthTransferV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T15:44:55.588384+00:00
-- url     : https://prove2.me/theorems/dee5886d-fa48-5fc1-8b24-a63fdd20f3b7
-- title:
--   Transfer normalized walk drift or upper crossings through a cofinal Poisson clock
-- statement:
--   For a count clock tending to infinity, a cofinal arrival sequence that realizes every count, an eventually positive lower bound for the time scale, and a bounded normalized remainder, a normalized random walk tending to negative infinity or taking arbitrarily large positive values at late indices has the same respective growth property after time change and addition of the remainder.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.2; Lévy–Itô compound Poisson skeleton transfer

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic
open Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem poissonClockNormalizedGrowthTransferV2
    (A : Nat → Real) (count : NNReal → Nat) (arrival : Nat → NNReal)
    (g r : NNReal → Real) (c K : Real) (hc : 0<c)
    (hcount : Tendsto count atTop atTop) (hArrival : Tendsto arrival atTop atTop)
    (hsample : ∀ n, count (arrival n) = n)
    (hg : ∀ᶠ t in atTop, c ≤ g t)
    (hr : ∀ᶠ t in atTop, |r t| ≤ K) :
    let Y := fun t => g t * A (count t) + r t
    (Tendsto A atTop atBot → Tendsto Y atTop atBot) ∧
    ((∀ a : Real, ∀ N : Nat, ∃ n≥N, a < A n) →
      ∀ a : Real, ∀ T : NNReal, ∃ t≥T, a < Y t) := by
  sorry
