-- Prove2me | Theorems.hex_e1.hex_42.Thm_Besicovitch_gramCertificates_wLower_8
-- name    : Besicovitch.gramCertificates_wLower_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:21.078275+00:00
-- url     : https://prove2.me/theorems/e14232f5-4220-5ac2-8887-56f55e5c6abf
-- title:
--   Besicovitch: gram Certificates w Lower 8
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L406-L407
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L406-L407

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_8 :
    (gramCertificates 8).wLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_8
