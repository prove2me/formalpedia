-- Prove2me | Theorems.hex_fa.hex_46.Thm_Gleason_cross_cross_left
-- name    : Gleason.cross_cross_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:05:47.940092+00:00
-- url     : https://prove2.me/theorems/fa46cd04-fe9a-4201-a9fe-cddaf11caa66
-- title:
--   Gleason: cross cross left
-- statement:
--   The vector triple product `(u × v) × w = ⟪u,w⟫ v − ⟪v,w⟫ u`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L76-L80
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L76-L80

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.cross_cross_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross (cross u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by sorry
