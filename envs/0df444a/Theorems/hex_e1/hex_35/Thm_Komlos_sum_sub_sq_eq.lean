-- Prove2me | Theorems.hex_e1.hex_35.Thm_Komlos_sum_sub_sq_eq
-- name    : Komlos.sum_sub_sq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:25:21.507198+00:00
-- url     : https://prove2.me/theorems/e135232e-6a84-4d61-94cb-26f349aa5013
-- title:
--   Komlos: sum sub sq eq
-- statement:
--   For `L²`-normalised `p` and `q`, the squared distance is `2 - 2 ⟨p, q⟩`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L29-L32
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L29-L32

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
variable {E : Type*}

theorem Komlos.sum_sub_sq_eq {ι : Type*} {s : Finset ι} {p q : ι → ℝ} (hp : ∑ i ∈ s, p i ^ 2 = 1)
    (hq : ∑ i ∈ s, q i ^ 2 = 1) : ∑ i ∈ s, (p i - q i) ^ 2 = 2 - 2 * ∑ i ∈ s, p i * q i := by sorry
