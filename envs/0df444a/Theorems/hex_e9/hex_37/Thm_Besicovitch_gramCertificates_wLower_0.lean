-- Prove2me | Theorems.hex_e9.hex_37.Thm_Besicovitch_gramCertificates_wLower_0
-- name    : Besicovitch.gramCertificates_wLower_0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:26.89742+00:00
-- url     : https://prove2.me/theorems/e9372dbc-05cd-56aa-b381-1b698f660582
-- title:
--   Besicovitch: gram Certificates w Lower 0
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L310-L311
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L310-L311

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_0 :
    (gramCertificates 0).wLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_0
