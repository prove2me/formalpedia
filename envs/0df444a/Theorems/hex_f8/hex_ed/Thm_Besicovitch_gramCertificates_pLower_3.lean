-- Prove2me | Theorems.hex_f8.hex_ed.Thm_Besicovitch_gramCertificates_pLower_3
-- name    : Besicovitch.gramCertificates_pLower_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:43.282533+00:00
-- url     : https://prove2.me/theorems/f8ed8010-9f4d-5031-ab8e-6c935a2f8ed9
-- title:
--   Besicovitch: gram Certificates p Lower 3
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L340-L341
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L340-L341

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_3 :
    (gramCertificates 3).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_3
