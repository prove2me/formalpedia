-- Prove2me | Theorems.hex_e8.hex_a1.Thm_Besicovitch_gramCertificates_wLower_13
-- name    : Besicovitch.gramCertificates_wLower_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:54.292163+00:00
-- url     : https://prove2.me/theorems/e8a10b03-2d4f-53d1-8284-ab4125c9a362
-- title:
--   Besicovitch: gram Certificates w Lower 13
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L466-L467
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L466-L467

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_13 :
    (gramCertificates 13).wLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_13
