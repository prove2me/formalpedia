-- Prove2me | Theorems.hex_fd.hex_76.Thm_Besicovitch_gramCertificates_wLower_25
-- name    : Besicovitch.gramCertificates_wLower_25
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:43.776502+00:00
-- url     : https://prove2.me/theorems/fd76f3a3-d2f8-5493-9b6b-887b5b6d2208
-- title:
--   Besicovitch: gram Certificates w Lower 25
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L610-L611
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L610-L611

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_25 :
    (gramCertificates 25).wLower = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_25
