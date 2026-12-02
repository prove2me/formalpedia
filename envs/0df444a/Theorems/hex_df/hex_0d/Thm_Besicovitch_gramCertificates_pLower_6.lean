-- Prove2me | Theorems.hex_df.hex_0d.Thm_Besicovitch_gramCertificates_pLower_6
-- name    : Besicovitch.gramCertificates_pLower_6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:02.252167+00:00
-- url     : https://prove2.me/theorems/df0dba1a-61fa-5c93-8e9f-cb9a1fcb5b61
-- title:
--   Besicovitch: gram Certificates p Lower 6
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L376-L377
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L376-L377

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_6 :
    (gramCertificates 6).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_6
