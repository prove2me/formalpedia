-- Prove2me | Theorems.hex_f5.hex_84.Thm_Besicovitch_gramCertificates_pUpper_24
-- name    : Besicovitch.gramCertificates_pUpper_24
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:30.249156+00:00
-- url     : https://prove2.me/theorems/f584b8f3-3853-53c2-ba41-7f529092cbee
-- title:
--   Besicovitch: gram Certificates p Upper 24
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L595-L596
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L595-L596

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_24 :
    (gramCertificates 24).pUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_24
