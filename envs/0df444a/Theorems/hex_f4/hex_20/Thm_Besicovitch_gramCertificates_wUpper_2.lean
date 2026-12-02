-- Prove2me | Theorems.hex_f4.hex_20.Thm_Besicovitch_gramCertificates_wUpper_2
-- name    : Besicovitch.gramCertificates_wUpper_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:42.565072+00:00
-- url     : https://prove2.me/theorems/f420481d-284a-5b0a-91e7-7bbba90dee5b
-- title:
--   Besicovitch: gram Certificates w Upper 2
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L337-L338
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L337-L338

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_2 :
    (gramCertificates 2).wUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_2
