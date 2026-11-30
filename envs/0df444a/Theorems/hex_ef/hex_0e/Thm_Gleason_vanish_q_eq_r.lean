-- Prove2me | Theorems.hex_ef.hex_0e.Thm_Gleason_vanish_q_eq_r
-- name    : Gleason.vanish_q_eq_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:30:43.741432+00:00
-- url     : https://prove2.me/theorems/ef0ef481-0652-4023-aa9f-367311255fe0
-- title:
--   Gleason: vanish q eq r
-- statement:
--   `h` vanishes on the great circle `⟪q, s⟫ = ⟪r, s⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L486-L495
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L486-L495

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  (heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s)
  (hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s)
  (hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s)
include F heven hrotp hrotr

theorem Gleason.vanish_q_eq_r (s : EuclideanSpace ℝ (Fin 3)) (hs : ‖s‖ = 1)
    (hqr : ⟪q, s⟫_ℝ = ⟪r, s⟫_ℝ) : h s = 0 := by sorry
