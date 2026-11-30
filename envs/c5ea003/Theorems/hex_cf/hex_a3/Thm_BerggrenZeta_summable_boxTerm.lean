-- Prove2me | Theorems.hex_cf.hex_a3.Thm_BerggrenZeta_summable_boxTerm
-- name    : BerggrenZeta.summable_boxTerm
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-14T01:23:56.981393+00:00
-- url     : https://prove2.me/theorems/cfa3637a-d751-4561-9779-9384d36b1fbf
-- title:
--   Summable boxTerm
-- statement:
--   Formal statement of `BerggrenZeta.summable_boxTerm` from the Aether Catalog (Novelty). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem BerggrenZeta.summable_boxTerm{s : ℝ} (hs : 1 < s) :
--       Summable (fun p : ℕ × ℕ => if p.2 < p.1 then (p.1 : ℝ) ^ (-(2 * s)) else 0) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/BerggrenTreeZetaAbscissa.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/BerggrenTreeZetaAbscissa.lean#L73

-- Thm stub generated from Novelty/BerggrenTreeZetaAbscissa.lean
import Mathlib
import Definitions.hex_4a.hex_6f.Def_Novelty_BerggrenTreeZetaAbscissa
import Definitions.hex_6d.hex_49.Def_Novelty_BerggrenTreeZetaCore

/-!
# The Berggren tree zeta function and its abscissa of convergence

The **tree zeta function** of the Berggren tree of primitive Pythagorean triples is the
Dirichlet series over the nodes of the tree, weighted by the hypotenuse:

`Z_tree(s) = ∑_{w ∈ {L,M,R}*} c(w)^{-s}`.

The moonshot conjecture attached to this project predicted that the abscissa of
convergence of `Z_tree` is governed by the **silver ratio** `1 + √2` — the eigenvalue
structure `3 ± 2√2` of the Berggren generators — for instance
`σ = log 3 / (2 log (1+√2)) ≈ 0.6232` (the "branching over silver growth" exponent), or
`log (1+√2) ≈ 0.8814`.

**This file refutes that prediction and computes the true answer: the abscissa is `1`.**

The mechanism is the growth dichotomy inside the tree: the middle (Pell) branch grows at
the silver rate `(1+√2)^{2k}`, but the two outer branches grow only *quadratically* in the
depth, so the tree contains far more small hypotenuses than a purely exponential branching
model predicts.  In fact — by the bijection `seedEquiv` of the core file — the nodes are in
bijection with Euclid seeds, so `Z_tree` is exactly the Dirichlet series of the primitive
Pythagorean hypotenuses counted with multiplicity, whose counting function is `Θ(H)`, and
the abscissa is `1`.

## Main results

* `summable_seedTerm_of_one_lt` — convergence for `s > 1` (an elementary two-dimensional
  comparison: at most `m` seeds have first coordinate `m`, and each contributes at most
  `m^{-2s}`);
* `not_summable_seedTerm_of_le_one` — divergence for every `s ≤ 1`.  The witness family is
  arithmetic: for each prime `q`, the seeds `(2q, n)` with `n` odd and `n < q` are
  admissible, contribute `≳ 1/(20 q)` in total, and `∑_q 1/q` diverges (Euler).
* `treeZeta_summable_iff` — **the abscissa of convergence of the tree zeta function is
  exactly `1`**;
* `treeZeta_abscissa_ne_silver` — the quantitative refutation: the abscissa is neither
  `log (1+√2)` nor `log 3 / (2 log (1+√2))`.
-/

open BerggrenZeta

-- open removed: section is not a namespace

/-! ## Part A. The tree zeta function as a Dirichlet series over Euclid seeds -/







/-! ## Part B. Convergence for `s > 1` -/

theorem BerggrenZeta.summable_boxTerm{s : ℝ} (hs : 1 < s) :
    Summable (fun p : ℕ × ℕ => if p.2 < p.1 then (p.1 : ℝ) ^ (-(2 * s)) else 0) := by sorry
