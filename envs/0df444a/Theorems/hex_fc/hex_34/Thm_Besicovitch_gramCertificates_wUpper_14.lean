-- Prove2me | Theorems.hex_fc.hex_34.Thm_Besicovitch_gramCertificates_wUpper_14
-- name    : Besicovitch.gramCertificates_wUpper_14
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:00.879611+00:00
-- url     : https://prove2.me/theorems/fc34d828-6845-5728-9786-8c33caed248b
-- title:
--   Besicovitch: gram Certificates w Upper 14
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L481-L482
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L481-L482

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_14 :
    (gramCertificates 14).wUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_14
