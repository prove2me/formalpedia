-- Prove2me | Definitions.hex_f6.hex_75.Def_Probability_HadwigerConverse
-- name    : Probability_HadwigerConverse
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-10T13:22:40.714245+00:00
-- url     : https://prove2.me/theorems/f675f200-f187-45be-9f64-29ecba4b3915
-- title:
--   Aether Catalog definitions — Probability_HadwigerConverse
-- statement:
--   Definition bundle for the Aether Catalog module `Probability.HadwigerConverse`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Probability/HadwigerConverse.lean by skeleton subtraction
import Mathlib
import Definitions.hex_5a.hex_6b.Def_Probability_HadwigerK3
/-
  The Converse of Hadwiger's Conjecture is False
  ==============================================

  Hadwiger's conjecture says `χ(G) ≥ k+1 ⟹ K_{k+1} ≼ G`.  A natural — and
  frequently conjectured — strengthening is that the two conditions are
  *equivalent*, i.e. that the chromatic number is **minor-monotone**:
  `H ≼ G ⟹ χ(H) ≤ χ(G)`.  This file refutes that with an explicit
  counterexample: the `6`-cycle is bipartite yet contracts onto a triangle.

  Main results:

  * `Hadwiger.C6_colorable_two`            : `C₆` is `2`-colourable.
  * `Hadwiger.completeMinor_three_C6`      : `K₃` is a minor of `C₆`
                                             (branch sets `{0,1}, {2,3}, {4,5}`).
  * `Hadwiger.chromaticNumber_not_minorMonotone` : the chromatic number is **not**
                                             minor-monotone.
  * `Hadwiger.converse_hadwiger_false`     : consequently the converse of
                                             Hadwiger's implication fails for
                                             `k = 2` (and hence the conjecture
                                             cannot be upgraded to an
                                             equivalence).

  -- !-- Lab Notes -- !--
  Hypothesis (Hypothesizer): contraction can *raise* the chromatic number, so
    the Hadwiger implication is strictly one-directional.
  Experiment (Experimenter): the smallest witness is the `6`-cycle: pairing up
    consecutive vertices `{0,1}, {2,3}, {4,5}` gives three connected, pairwise
    disjoint sets joined by the edges `1–2`, `3–4`, `5–0`, hence a `K₃` model,
    while the parity colouring shows `χ(C₆) = 2`.
  Analysis (Analyst): the phenomenon is exactly the failure of *odd* structure to
    be preserved under contraction — a bipartite graph can contract onto an odd
    cycle whenever it contains a cycle of length `≥ 4`.
  Critique (Critic): the witness must be checked to really be `C₆`
    (`SimpleGraph.cycleGraph 6`) and the colouring must be verified on all `36`
    ordered pairs; both are done by `decide` inside the proofs, but the
    surrounding statements are non-trivial mathematical claims.
  Synthesis (PI): Hadwiger's conjecture is an implication, never an equivalence;
    minor-closed classes therefore give upper bounds on `χ` only through the
    *excluded* minor, never through a contracted witness.
  -- !-- Lab Notes -- !--
-/

namespace Hadwiger

open SimpleGraph

/-- The `6`-cycle. -/
abbrev C6 : SimpleGraph (Fin 6) := cycleGraph 6





end Hadwiger


