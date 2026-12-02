-- Prove2me | Theorems.hex_ee.hex_f0.Thm_Besicovitch_gramCertificates_pLower_7
-- name    : Besicovitch.gramCertificates_pLower_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:05.373025+00:00
-- url     : https://prove2.me/theorems/eef092eb-b00a-58cd-8873-51a8142b31c9
-- title:
--   Besicovitch: gram Certificates p Lower 7
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L388-L389
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L388-L389

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_7 :
    (gramCertificates 7).pLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_7
