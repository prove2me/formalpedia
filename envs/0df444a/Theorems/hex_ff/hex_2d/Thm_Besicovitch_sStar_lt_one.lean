-- Prove2me | Theorems.hex_ff.hex_2d.Thm_Besicovitch_sStar_lt_one
-- name    : Besicovitch.sStar_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:14:31.513379+00:00
-- url     : https://prove2.me/theorems/ff2d2877-4a9f-577b-af1e-789ca84c1151
-- title:
--   Besicovitch: s Star lt one
-- statement:
--   The six-point endpoint is smaller than one.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L101-L102
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L101-L102

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.sStar_lt_one : sStar < 1 := by sorry
