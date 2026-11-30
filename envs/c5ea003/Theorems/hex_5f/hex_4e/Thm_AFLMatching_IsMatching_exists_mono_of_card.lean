-- Prove2me | Theorems.hex_5f.hex_4e.Thm_AFLMatching_IsMatching_exists_mono_of_card
-- name    : AFLMatching.IsMatching.exists_mono_of_card
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T14:56:39.735285+00:00
-- url     : https://prove2.me/theorems/5f4e9181-a6b0-40be-ada2-6f8842ba42e5
-- title:
--   Exists mono of card
-- statement:
--   Formal statement of `AFLMatching.IsMatching.exists_mono_of_card` from the Aether Catalog (Novelty). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem AFLMatching.IsMatching.exists_mono_of_card(M : Finset (Finset V)) (hM : IsMatching M)
--       {r : ℕ} (hr : 0 < r) (c : Finset V → Fin r) :
--       ∃ i : Fin r,
--         IsMatching (M.filter (fun e => c e = i)) ∧
--         (∀ e ∈ M.filter (fun e => c e = i), c e = i) ∧
--         r * (M.filter (fun e => c e = i)).card ≥ M.card := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/AFLMatching/Basic.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/AFLMatching/Basic.lean#L76

-- Thm stub generated from Novelty/AFLMatching/Basic.lean
import Mathlib
import Definitions.hex_39.hex_f4.Def_Novelty_AFLMatching_Basic

/-!
# Monochromatic matchings in colored uniform hypergraphs — Basic theory

This file develops the rigorous combinatorial core behind the *Alon–Frankl–Lovász
(AFL) matching bound* for "random-like" (bounded-degree / pseudorandom) hypergraphs.

We model a hypergraph as its edge set `H : Finset (Finset V)`, a *matching* as a
collection of pairwise-disjoint edges, and an `r`-edge-colouring as a function
`c : Finset V → Fin r`.

The two foundational results proved here are:

* `IsMatching.exists_mono_of_card` — **pigeonhole on a matching**: every `r`-colouring
  of a matching `M` contains a monochromatic sub-matching `M'` with `r * #M' ≥ #M`.
* `MaximalMatching.isCover` — **maximal matchings are vertex covers**: the union of
  the edges of a maximal matching meets every edge of the host hypergraph.

These feed (in `Bounds.lean`) into a clean lower bound on the size of a guaranteed
monochromatic matching in terms of the number of edges and the maximum degree.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): The classical AFL/Cockayne–Lorimer style monochromatic
matching guarantee for the *complete* hypergraph should already, in weak form, follow
from purely local data (edge count + maximum degree), with no completeness/pseudorandom
structure beyond bounded degree.  We test: "bounded degree alone forces a large
monochromatic matching".

Experiment (Experimenter): Formalize matchings, the maximal-matching-is-a-cover lemma,
and the colour pigeonhole.  Both are fully provable in Lean with no `sorry`.

Analysis (Analyst): The bounded-degree route yields the fraction `1/(r·t·Δ_norm)`,
i.e. asymptotically `n/(r·t)` for a `d`-regular-like host.  This is genuinely weaker
than the AFL target `n/(r+t-1)` — the gap `(r-1)(t-1) ≥ 0` (see `Bounds.lean`).  So
"bounded degree alone" is TRUE but NOT TIGHT; the AFL constant needs the global
LP/strip structure of the host.  Distinguishes "true but not the deep bound".

Critique (Critic): The cover lemma needs edges to be nonempty (else a maximal matching's
union could miss an empty edge); we carry `t`-uniformity / nonemptiness explicitly.

Synthesis (PI): Keep the two structural lemmas general (any vertex type, any matching),
defer the numeric assembly to `Bounds.lean`.
-/

open AFLMatching

open Finset

variable {V : Type*} [DecidableEq V]


/-
Any subset of a matching is a matching.
-/

/-
The empty collection is a matching.
-/

/-
**Pigeonhole on a matching.** Any `r`-colouring `c` of the edges of a matching `M`
admits a colour `i` whose colour class is a (mono-coloured) matching `M'` with
`r * #M' ≥ #M`.  Equivalently `M` contains a monochromatic matching of size at least
`#M / r`.
-/

theorem AFLMatching.IsMatching.exists_mono_of_card(M : Finset (Finset V)) (hM : IsMatching M)
    {r : ℕ} (hr : 0 < r) (c : Finset V → Fin r) :
    ∃ i : Fin r,
      IsMatching (M.filter (fun e => c e = i)) ∧
      (∀ e ∈ M.filter (fun e => c e = i), c e = i) ∧
      r * (M.filter (fun e => c e = i)).card ≥ M.card := by sorry
