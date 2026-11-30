-- Prove2me | Theorems.hex_fc.hex_ba.Thm_Komlos_tvDist_sq_le
-- name    : Komlos.tvDist_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:26:27.218566+00:00
-- url     : https://prove2.me/theorems/fcbaf3cd-b49d-4f53-8109-ccbab0ed5b8f
-- title:
--   Komlos: tv Dist sq le
-- statement:
--   Cauchy–Schwarz: the total variation distance between `p ^ 2` and `q ^ 2` is at most the
--   `L²` distance between `p` and `q`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L36-L55
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Hellinger.lean#L36-L55

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset
variable {E : Type*}

theorem Komlos.tvDist_sq_le {P Q : E →₀ ℝ} {s : Finset E} (hPs : P.support ⊆ s) (hQs : Q.support ⊆ s)
    {p q : E → ℝ} (hP : ∀ x ∈ s, P x = p x ^ 2) (hQ : ∀ x ∈ s, Q x = q x ^ 2)
    (hp : ∑ x ∈ s, p x ^ 2 = 1) (hq : ∑ x ∈ s, q x ^ 2 = 1) :
    tvDist P Q ^ 2 ≤ ∑ x ∈ s, (p x - q x) ^ 2 := by sorry
