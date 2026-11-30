-- Prove2me | Theorems.hex_db.hex_eb.Thm_Montgomery2016_theorem_1_1
-- name    : Montgomery2016.theorem_1_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:00:59.837564+00:00
-- url     : https://prove2.me/theorems/dbeb20fc-6f88-4d56-80ec-5fe04445988f
-- title:
--   Montgomery2016: theorem 1 1
-- statement:
--   **Theorem 1.1.** Let `r ≥ 3`. Every `K_r`-divisible `r`-partite graph whose parts have `n`
--   vertices each and in which every vertex has at least `(1 − 1/(10⁶r³))n` neighbours in every other
--   part has a fractional `K_r`-decomposition.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L72-L83
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/MontgomerySolution.lean#L72-L83

module
public import Mathlib
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
public import Definitions.hex_4a.hex_d2.Def_MontgomerySolution
set_option autoImplicit true
@[expose] public section
public section
open Montgomery2016
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem Montgomery2016.theorem_1_1 (r n : ℕ) (hr : 3 ≤ r) (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → Fin r) (hG : IsPartite G part) (hn : ∀ i, #{v | part v = i} = n)
    (hdiv : IsKrDivisible G part)
    (hdeg : ∀ v j, j ≠ part v → (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) * n ≤ degTo G part v j) :
    ∃ w, IsFracCliqueDecomp G r w := by sorry
