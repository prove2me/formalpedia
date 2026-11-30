-- Prove2me | Theorems.hex_84.hex_fb.Thm_ZKThreeColoring_acceptProb_le_one_sub_inv
-- name    : ZKThreeColoring.acceptProb_le_one_sub_inv
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-08T15:53:58.13285+00:00
-- url     : https://prove2.me/theorems/84fb345f-2802-48cb-bd2e-142592ef5436
-- title:
--   Soundness: for a graph that is not 3-colorable, no prover strategy (i.e.
-- statement:
--   **Soundness**: for a graph that is not 3-colorable, no prover strategy (i.e. no
--   committed assignment `f`) is accepted with probability larger than `1 - 1/|E|`.
--
--   ```lean
--   theorem ZKThreeColoring.acceptProb_le_one_sub_inv{E : Finset (V × V)} (hE : E.Nonempty)
--       (h : ¬ ThreeColorable E) (f : V → Fin 3) :
--       acceptProb E f ≤ 1 - 1 / E.card := by sorry
--
--
--
--   /-! ## Perfect zero knowledge
--
--   The verifier's view of a single round is the triple `(e, x, y)`: the edge it challenged
--   and the two colors that were opened. We compute its distribution exactly. -/
--
--
--
--
--
--
--
--
--
--
--
--   /-! ## The soundness bound is tight: the instance `K₄`
--
--   The complete graph on four vertices is not 3-colourable, yet a cheating prover can commit
--   to an assignment that survives all but one of its six edges. So the bound
--   `acceptProb ≤ 1 - 1/|E|` of `acceptProb_le_one_sub_inv` cannot be improved. -/
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Shared/ZeroKnowledge/ThreeColoringZK.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Shared/ZeroKnowledge/ThreeColoringZK.lean#L100

-- Thm stub generated from Shared/ZeroKnowledge/ThreeColoringZK.lean
import Mathlib
import Definitions.hex_5e.hex_77.Def_Shared_ZeroKnowledge_ThreeColoringZK

/-!
# The GMW zero-knowledge proof for graph 3-colorability

This file formalizes the Goldreich–Micali–Wigderson interactive proof that a graph is
3-colorable, and proves its three defining properties in a purely combinatorial,
quantitative form: every probability is realized as a ratio of cardinalities of explicit
finite sets.

The protocol on a graph with vertex set `V` and edge list `E : Finset (V × V)`:

* the prover holds a proper 3-coloring `c : V → Fin 3`, picks a uniformly random
  permutation `π` of the three colors and commits to `π ∘ c` vertex by vertex;
* the verifier picks a uniformly random edge `e ∈ E`, asks the prover to open the two
  endpoints, and accepts iff the two revealed colors differ.

## Main results

* `acceptProb_eq_one_of_isProper` — perfect completeness.
* `acceptProb_le_one_sub_inv` — soundness: if the graph is *not* 3-colorable then no
  committed assignment is accepted with probability more than `1 - 1/|E|`.
* `soundness_amplified` — `k` independent repetitions give error at most `exp (-k/|E|)`.
* `zk_perfect` — perfect zero knowledge: the distribution of the verifier's view is
  *equal* to the output distribution of the witness-free simulator `simProb`.
* `zk_statDist_eq_zero` — the same statement phrased with statistical distance.
* `zk_witness_indistinguishable` — two different proper colorings induce literally the
  same view distribution, so the transcript carries no information about the witness.

The heart of the zero-knowledge argument is `perm3_pair_count`: the symmetric group on
three colors acts *sharply transitively* on ordered pairs of distinct colors, so opening
an edge of a randomly recolored proper coloring reveals a uniformly random ordered pair
of distinct colors, independently of the witness.
-/

open Finset

open ZKThreeColoring

variable {V : Type*}

/-! ## The protocol -/








/-! ## Completeness -/



/-! ## Soundness -/


variable [DecidableEq V]

theorem ZKThreeColoring.acceptProb_le_one_sub_inv{E : Finset (V × V)} (hE : E.Nonempty)
    (h : ¬ ThreeColorable E) (f : V → Fin 3) :
    acceptProb E f ≤ 1 - 1 / E.card := by sorry
