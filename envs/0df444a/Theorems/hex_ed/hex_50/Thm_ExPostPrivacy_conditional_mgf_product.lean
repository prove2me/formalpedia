-- Prove2me | Theorems.hex_ed.hex_50.Thm_ExPostPrivacy_conditional_mgf_product
-- name    : ExPostPrivacy.conditional_mgf_product
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:30:28.586232+00:00
-- url     : https://prove2.me/theorems/ed508c74-a741-5a52-a9ed-58e1efc0f165
-- title:
--   Exponential products of arbitrary conditional increments
-- statement:
--   Consider a process with randomized adaptive requests and a fixed input. Suppose each measurable real increment, conditional on every history and next request, has exponential moment at order one bounded by one. Then the exponential of their cumulative sum is integrable at every finite horizon and its integral over every history event does not increase in the next step.
-- source:
--   Supporting lemma for Rogers et al. https://arxiv.org/pdf/2306.13824 Equation (2). Generalizes the forward argument to conditional exponential moment bounds.

import Definitions.hex_28.hex_07.Def_ExPostPrivacy_Martingales

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem conditional_mgf_product {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (l : (n : ℕ) → Hist R Y n × R → Y → ℝ)
    (hl : ∀ n, Measurable (Function.uncurry (l n)))
    (hs : ∀ n h, (∫⁻ y, ENNReal.ofReal (Real.exp (l n h y)) ∂(P.rule n h).law x) ≤ 1) :
    let ν := interLaw P A x
    let M := fun (n : ℕ) (w : Path R Y) =>
      Real.exp (∑ i ∈ Finset.range n, l i (context i w) (w i).2)
    ∀ n, Integrable (M n) ν ∧
      ∀ S : Set (Hist R Y n), MeasurableSet S →
        let E := {w : Path R Y | (fun i : Fin n => w i.val) ∈ S}
        (∫ w in E, M (n+1) w ∂ν) ≤ ∫ w in E, M n w ∂ν := by sorry

end ExPostPrivacy
