-- Prove2me | Theorems.hex_76.hex_0b.Thm_ZK_Graph3Coloring_hvzk_bijection
-- name    : ZK.Graph3Coloring.hvzk_bijection
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T03:08:48.749896+00:00
-- url     : https://prove2.me/theorems/760b66c4-c81e-4c19-82b5-09491d84921e
-- title:
--   Honest-verifier zero knowledge (perfect).
-- statement:
--   **Honest-verifier zero knowledge (perfect).** For a fixed challenged edge with
--   distinct endpoint colours `a ≠ b`, the map sending a colour permutation to the
--   opened pair is a bijection from `S₃` onto the ordered pairs of *distinct* colours.
--
--   Consequently the real verifier view (a uniformly random `π` pushed through this
--   map) is distributed exactly like the simulator's uniform sample over distinct
--   ordered pairs — a distribution that does not depend on the actual colouring `c`.
--   This is precisely perfect honest-verifier zero knowledge. The proof combines the
--   injectivity lemma `hvzk_view_injective` with the cardinality equality
--   `|S₃| = 6 = |{p : Fin 3 × Fin 3 // p.1 ≠ p.2}|`.
--
--   ```lean
--   theorem ZK.Graph3Coloring.hvzk_bijection(a b : Fin 3) (hab : a ≠ b) :
--       Function.Bijective
--         (fun π : Equiv.Perm (Fin 3) =>
--           (⟨revealedView a b π, revealedView_distinct a b hab π⟩ :
--             {p : Fin 3 × Fin 3 // p.1 ≠ p.2})) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/ZeroKnowledge/Graph3Coloring.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/ZeroKnowledge/Graph3Coloring.lean#L146

-- Thm stub generated from Cryptography/ZeroKnowledge/Graph3Coloring.lean
import Mathlib
import Definitions.hex_20.hex_8c.Def_Cryptography_ZeroKnowledge_Graph3Coloring

/-!
# Zero-Knowledge Proof for Graph 3-Colourability

This file formalizes the classical **interactive zero-knowledge proof system for
graph 3-colourability** (Goldreich–Micali–Wigderson). A graph is given by a
finite vertex type `V` and a `Finset` of edges `E : Finset (V × V)`. A 3-colouring
is a map `c : V → Fin 3`; it is *proper* when adjacent vertices get distinct
colours.

The protocol: the prover holds a proper colouring `c`, samples a uniformly random
permutation `π ∈ S₃` of the three colours, and commits to `π ∘ c`. The verifier
challenges a uniformly random edge `(u, v)`; the prover opens the two committed
colours `(π (c u), π (c v))`; the verifier accepts iff they differ.

## Main results

* `completeness` — applying any colour permutation to a proper colouring yields a
  proper colouring, so the honest prover always opens distinct colours.
* `soundness_exists_catch` / `soundness_catch_card` / `soundness_prob` — if the
  committed colouring is not proper, at least one edge "catches" the prover, so a
  random-edge verifier rejects with probability `≥ 1/|E|`.
* `revealedView_distinct` — the opened pair always consists of distinct colours.
* `hvzk_view_injective` and `hvzk_bijection` — **honest-verifier zero knowledge**:
  for a fixed challenged edge with distinct endpoint colours `a ≠ b`, the map
  `π ↦ (π a, π b)` is a bijection from `S₃` onto the ordered pairs of distinct
  colours. Hence the real view is distributed *exactly* like the simulator's
  uniform sample over distinct pairs — independent of the actual colouring.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): The GMW 3-colouring protocol is *perfectly* honest-
verifier zero knowledge over `Fin 3`, not merely statistically, because
`|S₃| = 6 = |{(a,b) : a ≠ b}|`.

Experiment (Experimenter): Modelled the commitment as `π ∘ c` and the opened
view as `(π a, π b)`. Verified completeness via injectivity of `π`, soundness via
`push_neg` on the properness predicate, and HVZK via a cardinality/injectivity
argument: an injection between two equal-size finite sets is a bijection.

Analysis (Analyst): Perfect HVZK is special to `n = 3` colours (where the symmetric
group order matches the number of distinct ordered pairs). For `n > 3` the map
`π ↦ (π a, π b)` is no longer surjective onto distinct pairs from a single
permutation orbit; one needs the full uniform commitment, still giving perfect
HVZK but via a different counting argument. The "true but hard" part avoided here
is full (malicious-verifier) zero knowledge, which requires modelling rewinding.

Critique (Critic): The bijection theorem is non-vacuous — it genuinely requires
`a ≠ b` (checked) and uses injectivity plus equal cardinality, not `decide`-only.
Soundness is stated as a strictly positive probability bound, not `True`.

Synthesis (PI): These three pillars (completeness, soundness gap, perfect HVZK)
constitute a complete proof that 3-colourability admits a zero-knowledge proof.
-- !-- Lab Notes -- !--
-/

open ZK.Graph3Coloring

open Finset

variable {V : Type*}


/-! ## Completeness -/


/-! ## Soundness -/




/-! ## Honest-verifier zero knowledge -/

theorem ZK.Graph3Coloring.hvzk_bijection(a b : Fin 3) (hab : a ≠ b) :
    Function.Bijective
      (fun π : Equiv.Perm (Fin 3) =>
        (⟨revealedView a b π, revealedView_distinct a b hab π⟩ :
          {p : Fin 3 × Fin 3 // p.1 ≠ p.2})) := by sorry
