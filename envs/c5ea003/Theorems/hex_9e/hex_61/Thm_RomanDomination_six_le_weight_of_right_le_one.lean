-- Prove2me | Theorems.hex_9e.hex_61.Thm_RomanDomination_six_le_weight_of_right_le_one
-- name    : RomanDomination.six_le_weight_of_right_le_one
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:43:00.46053+00:00
-- url     : https://prove2.me/theorems/9e619643-08b1-4f98-9e77-432a9bd3ae27
-- title:
--   Branch of the `6`-bound: the right weight is at most `1`.
-- statement:
--   Branch of the `6`-bound: the right weight is at most `1`.
--
--   ```lean
--   theorem RomanDomination.six_le_weight_of_right_le_one(hm : 3 ≤ m) (hf : IsDRDF (K m n) f)
--       (hb : ∑ j, f (Sum.inr j) ≤ 1) : 6 ≤ weight f := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/RomanDomination/DoubleRoman.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/RomanDomination/DoubleRoman.lean#L421

-- Thm stub generated from Geometry/RomanDomination/DoubleRoman.lean
import Mathlib
import Definitions.hex_01.hex_f1.Def_Geometry_RomanDomination_ConvexBipartite
import Definitions.hex_06.hex_84.Def_Geometry_RomanDomination_DoubleRoman
import Definitions.hex_3e.hex_c4.Def_Geometry_RomanDomination_Variants
/-
# The double Roman domination number of the complete bipartite graph

This file computes `γ_dR(K_{m,n})` exactly for all `m, n ≥ 1`.  Writing
`k = min m n`, the answer is

```
γ_dR(K_{m,n}) = 3   if k = 1,
              = 4   if k = 2,
              = 6   if k ≥ 3.
```

Note that this is *not* of the shape `min 6 (k + 2)`: the value jumps from `4`
to `6`, skipping `5`.

The lower bounds are obtained from the local conditions defining a double Roman
dominating function, applied to a `0`-labelled vertex on each side; the upper
bounds come from three explicit labellings (`3` on the unique left vertex,
`2` on both left vertices, and `3` on one vertex of each side).

Along the way we prove the general bound `3 ≤ γ_dR(G)` for every graph with at
least two vertices.
-/


open RomanDomination

open Finset

/-! ### General weight plumbing -/


variable {α : Type*} [Fintype α] [DecidableEq α] {g : α → ℕ}





/-! ### The general lower bound `3 ≤ γ_dR(G)` -/


variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]







/-! ### Local consequences of the double Roman conditions on `K_{m,n}` -/


variable {m n : ℕ} {f : Fin m ⊕ Fin n → ℕ}














/-! ### Explicit double Roman dominating functions of `K_{m,n}` -/


variable {m n : ℕ}











/-! ### Lower bounds for `K_{m,n}` -/


variable {m n : ℕ} {f : Fin m ⊕ Fin n → ℕ}

theorem RomanDomination.six_le_weight_of_right_le_one(hm : 3 ≤ m) (hf : IsDRDF (K m n) f)
    (hb : ∑ j, f (Sum.inr j) ≤ 1) : 6 ≤ weight f := by sorry
