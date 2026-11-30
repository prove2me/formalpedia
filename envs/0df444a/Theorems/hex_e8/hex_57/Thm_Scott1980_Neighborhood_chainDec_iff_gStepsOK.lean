-- Prove2me | Theorems.hex_e8.hex_57.Thm_Scott1980_Neighborhood_chainDec_iff_gStepsOK
-- name    : Scott1980.Neighborhood.chainDec_iff_gStepsOK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:47.37938+00:00
-- url     : https://prove2.me/theorems/e8573f41-a68e-5ac7-a126-1e36a99a41c1
-- title:
--   Neighborhood: chain Dec iff g Steps OK
-- statement:
--   `chainDec` is equivalent to `gStepsOK` of the least map, via the inclusion char's spec and
--   `Xenum (codePair a b) = [X_a, X_b]`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L182-L204
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L182-L204

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.chainDec_iff_gStepsOK (gN : ℕ → ℕ)
    (hgN : ∀ c, gN c = 1 ↔ (stepFun (funListOf P P (decodeList c))
      : Set (ApproximableMap V V)).Nonempty) (fincl : ℕ → ℕ)
    (hfincl : ∀ s, fincl s = 1 ↔ Xenum P P gN s.unpair.1 ⊆ Xenum P P gN s.unpair.2) (c : ℕ) :
    ∀ (full : List ℕ) (a : ℕ),
      chainDec fincl c a full ↔
        gStepsOK (toApproxMap ((funSpace V V).principal (Xenum_mem P P gN hgN c))) P a full := by sorry
