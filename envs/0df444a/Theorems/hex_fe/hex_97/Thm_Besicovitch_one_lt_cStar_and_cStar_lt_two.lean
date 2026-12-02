-- Prove2me | Theorems.hex_fe.hex_97.Thm_Besicovitch_one_lt_cStar_and_cStar_lt_two
-- name    : Besicovitch.one_lt_cStar_and_cStar_lt_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:11:38.20039+00:00
-- url     : https://prove2.me/theorems/fe972ea6-19a3-5797-8133-f12eb4a1b106
-- title:
--   Besicovitch: one lt c Star and c Star lt two
-- statement:
--   Twice the endpoint lies strictly between one and two.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L105-L107
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointBridge.lean#L105-L107

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.one_lt_cStar_and_cStar_lt_two : 1 < cStar ∧ cStar < 2 := by sorry
