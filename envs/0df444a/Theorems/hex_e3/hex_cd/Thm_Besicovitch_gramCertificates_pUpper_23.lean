-- Prove2me | Theorems.hex_e3.hex_cd.Thm_Besicovitch_gramCertificates_pUpper_23
-- name    : Besicovitch.gramCertificates_pUpper_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:11.293028+00:00
-- url     : https://prove2.me/theorems/e3cd0fbf-50dd-5d0a-9256-925e11cdc583
-- title:
--   Besicovitch: gram Certificates p Upper 23
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L583-L584
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L583-L584

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_23 :
    (gramCertificates 23).pUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_23
