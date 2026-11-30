-- Prove2me | Theorems.hex_e9.hex_16.Thm_PebblingLean_Hypercube_oneCenterContributionSecondMoment_eq_sum
-- name    : PebblingLean.Hypercube.oneCenterContributionSecondMoment_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T05:51:46.655016+00:00
-- url     : https://prove2.me/theorems/e916bb37-7194-4ebd-996b-99509199ab94
-- title:
--   Hypercube: one Center Contribution Second Moment eq sum
-- statement:
--   The Hypercube construction uses the one Center Contribution Second Moment eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L92-L98
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/PebblingLean/UpperBoundProbability.lean#L92-L98

module
public import Definitions.hex_77.hex_2b.Def_LeanPool_PebblingLean_Concentration
public import Definitions.hex_c7.hex_2e.Def_LeanPool_PebblingLean_UpperBoundDelivery
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Tactic.Positivity.Finset
public import Definitions.hex_de.hex_b6.Def_LeanPool_PebblingLean_UpperBoundProbability
set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open Pebbling
open FiniteProbability

theorem PebblingLean.Hypercube.oneCenterContributionSecondMoment_eq_sum {n rIn rOut : ℕ}
    (target : HypercubeVertex n) :
    oneCenterContributionSecondMoment rIn rOut target =
      (∑ center : HypercubeVertex n,
          ((annulusContribution rIn rOut target center) ^ 2 : ℚ)) /
        (2 ^ n : ℚ) := by sorry
