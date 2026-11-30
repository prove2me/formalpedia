-- Prove2me | Theorems.hex_8d.hex_ae.Thm_Hadwiger_completeMinor_of_branches
-- name    : Hadwiger.completeMinor_of_branches
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-10T23:38:44.943331+00:00
-- url     : https://prove2.me/theorems/8dae8ab1-449f-4704-a895-ad4093e8f0da
-- title:
--   Building a complete minor out of a family of branch sets.
-- statement:
--   Building a complete minor out of a family of branch sets.
--
--   ```lean
--   theorem Hadwiger.completeMinor_of_branches{n : ℕ} (b : Fin n → Set V)
--       (hne : ∀ i, (b i).Nonempty)
--       (hdisj : ∀ i j, i ≠ j → Disjoint (b i) (b j))
--       (hconn : ∀ i, SetConnected G (b i))
--       (hedge : ∀ i j, i ≠ j → ∃ x ∈ b i, ∃ y ∈ b j, G.Adj x y) :
--       CompleteMinor n G := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Probability/HadwigerK3.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Probability/HadwigerK3.lean#L51

-- Thm stub generated from Probability/HadwigerK3.lean
import Mathlib
import Definitions.hex_91.hex_86.Def_Probability_HadwigerCore
import Definitions.hex_5a.hex_6b.Def_Probability_HadwigerK3
/-
  Complete Minors from Branch Families, and `K₃` from a Cycle
  ==========================================================

  This file supplies the *construction* side of the Hadwiger development:

  * `Hadwiger.CompleteMinor n G`               : `Kₙ` is a minor of `G`.
  * `Hadwiger.completeMinor_of_branches`       : a family of pairwise disjoint,
                                                 non-empty, connected, pairwise
                                                 linked vertex sets produces a
                                                 `Kₙ` minor.
  * `Hadwiger.completeMinor_three_of_not_isAcyclic` : **every graph containing a
                                                 cycle has `K₃` as a minor** —
                                                 the contraction half of
                                                 Hadwiger's conjecture for
                                                 `k = 2`.
  * `Hadwiger.completeMinor_two_of_adj`        : an edge gives a `K₂` minor.
  * `Hadwiger.completeMinor_one`               : a vertex gives a `K₁` minor.

  -- !-- Lab Notes -- !--
  Hypothesis (Hypothesizer): a cycle of any length `n ≥ 3` should contract to a
    triangle by splitting it into the three arcs `{g₀}`, `{g₁}`, `{g₂,…,g_{n-1}}`.
  Experiment (Experimenter): the third arc is realised as the support of the
    walk `(c.take (n-1)).drop 2`, whose vertices are exactly `c.getVert i` for
    `2 ≤ i ≤ n-1` (computed from `take_getVert`, `drop_getVert`, `take_length`,
    `drop_length`).  Connectivity is `setConnected_support`; disjointness comes
    from `IsCycle.getVert_injOn'`, injectivity of `getVert` on `{i ≤ n-1}`.
  Analysis (Analyst): the three linking edges are `g₀g₁`, `g₁g₂` and
    `g_{n-1}g_n = g_{n-1}g₀`, all instances of `adj_getVert_succ`; the corner
    case `n = 3` is *not* special — then the third arc is the singleton `{g₂}`
    and the same three edges do the job.
  Critique (Critic): a shorter "the cycle contains a triangle" argument is
    simply false for `n > 3`; contraction is genuinely needed, which is why the
    arc bookkeeping cannot be avoided.
  Synthesis (PI): combined with `colorable_two_of_isAcyclic` this closes
    Hadwiger's conjecture for `k = 2`.
  -- !-- Lab Notes -- !--
-/

open Hadwiger

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem Hadwiger.completeMinor_of_branches{n : ℕ} (b : Fin n → Set V)
    (hne : ∀ i, (b i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hconn : ∀ i, SetConnected G (b i))
    (hedge : ∀ i j, i ≠ j → ∃ x ∈ b i, ∃ y ∈ b j, G.Adj x y) :
    CompleteMinor n G := by sorry
