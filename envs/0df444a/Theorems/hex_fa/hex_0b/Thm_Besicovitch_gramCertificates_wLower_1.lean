-- Prove2me | Theorems.hex_fa.hex_0b.Thm_Besicovitch_gramCertificates_wLower_1
-- name    : Besicovitch.gramCertificates_wLower_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:31.244889+00:00
-- url     : https://prove2.me/theorems/fa0bc558-7762-52f9-92da-b50cd92ac42a
-- title:
--   Besicovitch: gram Certificates w Lower 1
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L322-L323
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L322-L323

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_1 :
    (gramCertificates 1).wLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_1
