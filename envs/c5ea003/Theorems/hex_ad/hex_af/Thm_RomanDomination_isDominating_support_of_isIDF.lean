-- Prove2me | Theorems.hex_ad.hex_af.Thm_RomanDomination_isDominating_support_of_isIDF
-- name    : RomanDomination.isDominating_support_of_isIDF
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:45:15.502314+00:00
-- url     : https://prove2.me/theorems/adafa40c-835e-4c1d-b4fc-035dc1dd0754
-- title:
--   The support of an Italian dominating function is a dominating set.
-- statement:
--   The support of an Italian dominating function is a dominating set.
--
--   ```lean
--   theorem RomanDomination.isDominating_support_of_isIDF{f : V → ℕ} (h : IsIDF G f) :
--       IsDominating G (Finset.univ.filter fun v => 1 ≤ f v) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/RomanDomination/Variants.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/RomanDomination/Variants.lean#L276

-- Thm stub generated from Geometry/RomanDomination/Variants.lean
import Mathlib
import Definitions.hex_3e.hex_c4.Def_Geometry_RomanDomination_Variants
/-
# Roman-type domination parameters and the inequality chain

This file develops, from scratch, the family of *Roman-type domination* parameters
studied in the literature on Roman domination and its variants:

* the **domination number** `gammaDom G`,
* the **Roman domination number** `gammaR G`,
* the **Italian (a.k.a. Roman-{2}) domination number** `gammaI G`,
* the **double Roman domination number** `gammaDR G`,
* the **perfect Roman domination number** `gammaPR G`,
* the **unique response Roman domination number** `gammaUR G`.

All of them are defined as an infimum of the weight `∑ v, f v` over a class of
functions `f : V → ℕ` satisfying a local protection condition, and all of them are
well defined (the defining set of weights is non-empty) for every finite graph.

The main results are the classical comparison inequalities relating these six
parameters, together with the general upper bound `γ_R(G) ≤ n` and the exact value
`γ_R(G) = n` for the edgeless graph.
-/


open RomanDomination

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]



variable (G : SimpleGraph V) [DecidableRel G.Adj]















variable (G : SimpleGraph V) [DecidableRel G.Adj]









/-! ### Membership and minimality plumbing -/
















/-! ### Elementary weight computations -/


variable (f : V → ℕ) (S : Finset V)








/-! ### Transfer constructions between the variants -/


variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in

theorem RomanDomination.isDominating_support_of_isIDF{f : V → ℕ} (h : IsIDF G f) :
    IsDominating G (Finset.univ.filter fun v => 1 ≤ f v) := by sorry
