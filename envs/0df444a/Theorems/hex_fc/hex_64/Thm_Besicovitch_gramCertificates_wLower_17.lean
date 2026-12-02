-- Prove2me | Theorems.hex_fc.hex_64.Thm_Besicovitch_gramCertificates_wLower_17
-- name    : Besicovitch.gramCertificates_wLower_17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:21.208161+00:00
-- url     : https://prove2.me/theorems/fc6426a9-20fa-5e23-8038-22ffda06a7fc
-- title:
--   Besicovitch: gram Certificates w Lower 17
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L514-L515
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L514-L515

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_17 :
    (gramCertificates 17).wLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_17
