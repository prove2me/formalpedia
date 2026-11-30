-- Prove2me | Theorems.hex_ff.hex_8e.Thm_Scott1980_Neighborhood_Exercise619_N_eq_solution
-- name    : Scott1980.Neighborhood.Exercise619.N_eq_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:09.803881+00:00
-- url     : https://prove2.me/theorems/ff8e37b5-e4ae-5083-9062-8f6e295e3c69
-- title:
--   Exercise619: N eq solution
-- statement:
--   **`N ≅ {{0},{0,Λ}} ⊕ N` has a solution.** There is `Γ` (the vertical naturals' token set) with
--   `Γ = tok(NExpr({Γ}))`, so `{Γ} ◁ NExpr({Γ})` and Theorem 6.14 applies.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L116-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L116-L119

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.N_eq_solution :
    ∃ (Γ : Set Str) (h : Γ.Nonempty),
      (singletonSys Γ h).sys ◁ (NExpr.obj (singletonSys Γ h)).sys := by sorry
