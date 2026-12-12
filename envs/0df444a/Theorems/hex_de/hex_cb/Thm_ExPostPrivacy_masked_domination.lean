-- Prove2me | Theorems.hex_de.hex_cb.Thm_ExPostPrivacy_masked_domination
-- name    : ExPostPrivacy.masked_domination
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T04:39:33.74748+00:00
-- url     : https://prove2.me/theorems/decb6c89-e376-5fbe-9ccb-874307e42489
-- title:
--   Propagation of conditional domination through a predictable filter
-- statement:
--   Consider two processes answering the same adaptive requests on a fixed input. Each admitted answer law of the first dominates the corresponding law of the second with weight one minus the proposed exception rate. If admitted cumulative rates never exceed δ in [0,1], the entire first masked law dominates the second with weight 1−δ. No divergence hypothesis is needed.
-- source:
--   Supporting generalization of Rogers et al., https://arxiv.org/pdf/2306.13824, Theorem 6, proof of Equation (5). Applies to general predictable gates and the complete masked transcript.

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem masked_domination {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P H : Process X R Y)
    (A : RequestStrategy R Y) (x : X) (d : Rate R Y) (g : Gate R Y)
    (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      ENNReal.ofReal (1 - d.val n h) • (H.rule n h).law x ≤ (P.rule n h).law x) :
    ENNReal.ofReal (1 - δ) • output H A g x ≤ output P A g x := by sorry

end ExPostPrivacy
