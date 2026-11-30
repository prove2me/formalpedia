-- Prove2me | Theorems.hex_e3.hex_e7.Thm_SumsDifferences_pushWeight_prod
-- name    : SumsDifferences.pushWeight_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:08:05.171001+00:00
-- url     : https://prove2.me/theorems/e3e722e5-f115-554b-aca2-8d046e50f85f
-- title:
--   Sums Differences: push Weight prod
-- statement:
--   The pushforward weight of a product law along a pair of coordinatewise variables is the
--   product of the two pushforward weights.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L98-L109
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/EntropyCompute.lean#L98-L109

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]

theorem SumsDifferences.pushWeight_prod {s₁ : Finset ι} {s₂ : Finset κ} {p₁ : ι → ℝ} {p₂ : κ → ℝ}
    {f₁ : ι → α} {f₂ : κ → β} (a : α) (b : β) :
    pushWeight (s₁ ×ˢ s₂) (fun z => p₁ z.1 * p₂ z.2) (fun z => (f₁ z.1, f₂ z.2)) (a, b)
      = pushWeight s₁ p₁ f₁ a * pushWeight s₂ p₂ f₂ b := by sorry
