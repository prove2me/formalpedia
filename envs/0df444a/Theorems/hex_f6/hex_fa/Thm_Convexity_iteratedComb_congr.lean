-- Prove2me | Theorems.hex_f6.hex_fa.Thm_Convexity_iteratedComb_congr
-- name    : Convexity.iteratedComb_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:11.148328+00:00
-- url     : https://prove2.me/theorems/f6fa04e2-4123-4723-96ed-7f4e8f279da8
-- title:
--   Convexity: iterated Comb congr
-- statement:
--   The source theorem `Convexity.iteratedComb_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L25-L30

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

theorem Convexity.iteratedComb_congr {cw1 cw2 : ℕ → ℕ → StdSimplex R ℕ} {k : ℕ}
    (h : ∀ i ≤ k, cw1 i = cw2 i) :
    iteratedComb cw1 k = iteratedComb cw2 k := by sorry
