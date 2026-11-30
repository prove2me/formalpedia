-- Prove2me | Theorems.hex_30.hex_90.Thm_TropicalLA_exists_tight_critPotential
-- name    : TropicalLA.exists_tight_critPotential
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T19:48:55.804832+00:00
-- url     : https://prove2.me/theorems/3090aee6-187f-4bb9-bf09-8f493cd73d34
-- title:
--   Tightness: in every row the critical potential attains its bound, at a support edge.
-- statement:
--   Tightness: in every row the critical potential attains its bound, at a support edge.
--
--   ```lean
--   theorem TropicalLA.exists_tight_critPotential{c₀ : ι} (hc₀ : IsCriticalNode A lam c₀) (i : ι) :
--       ∃ j, A i j ≠ ⊥ ∧
--         normApprox A lam i j + critPotential A lam c₀ j = critPotential A lam c₀ i := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Algebra/TropicalLinearAlgebra/TropicalReducible.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Algebra/TropicalLinearAlgebra/TropicalReducible.lean#L437

-- Thm stub generated from Algebra/TropicalLinearAlgebra/TropicalReducible.lean
import Mathlib
import Definitions.hex_f7.hex_6e.Def_Algebra_TropicalLinearAlgebra_TropicalIrreducible
import Definitions.hex_a5.hex_5b.Def_Algebra_TropicalLinearAlgebra_TropicalReducible
/-
# The general (reducible) tropical Perron–Frobenius theorem

`TropicalIrreducible.lean` proves that an **irreducible** max-plus matrix with `⊥ = −∞`
entries has a finite eigenvector, and refutes the converse.  This file gives the exact
characterisation, with no connectivity hypothesis at all:

> `A : Matrix ι ι (WithBot ℝ)` has a finite eigenvector for the eigenvalue `lam`
> **iff**
> (a) every closed walk in the support digraph has mean weight at most `lam`
>     (`AllSuppCyclesLe`), and
> (b) every vertex is joined by a support walk to a vertex lying on a closed support walk
>     of mean weight exactly `lam` — a *critical node* (`ReachesCritical`).

This is `tropEigenBot_iff_criticalReachable`.  It contains the irreducible case (there
every vertex reaches every other, and a critical cycle exists) and explains the
counterexample `diag(0,0)` of the previous file (each of the two vertices carries its own
critical loop, so (b) holds even though the digraph is disconnected).

The construction of the eigenvector is a *critical potential*: `v j` is the largest weight
of a normalised support walk from `j` to a critical node.  Two devices make it usable in
Lean:

* walks are cut down to length `≤ n = |ι|` by `exists_short_suppWalk_ge`, an excision
  lemma that preserves the support and does not decrease the weight (the excised closed
  sub-walks have nonpositive normalised weight by (a));
* the maximum is taken over the finite index set `range n ×ˢ univ` of the *penalised*
  matrix `normApprox A lam` (each `⊥` is replaced by a large negative number).  A separate
  estimate shows the penalty is so large that the optimal walk never uses a `⊥` position,
  so the penalised optimum is genuinely a maximum over support walks.
-/

open TropicalLA

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ## Critical nodes and the two conditions -/


variable (A : Matrix ι ι (WithBot ℝ)) (lam : ℝ)





variable {A : Matrix ι ι (WithBot ℝ)} {lam : ℝ}

/-! ## Necessity of the two conditions -/




/-! ## Excision preserving the support -/


/-! ## The penalised normalised matrix -/


variable (A lam)




variable {A lam}












/-! ## The critical potential -/






/-! ## Sufficiency of the two conditions -/


variable (hle : AllSuppCyclesLe A lam) (hreach : ReachesCritical A lam)







include hle hreach in

theorem TropicalLA.exists_tight_critPotential{c₀ : ι} (hc₀ : IsCriticalNode A lam c₀) (i : ι) :
    ∃ j, A i j ≠ ⊥ ∧
      normApprox A lam i j + critPotential A lam c₀ j = critPotential A lam c₀ i := by sorry
