-- Prove2me | Theorems.hex_dc.hex_f1.Thm_Besicovitch_gramCertificates_wUpper_27
-- name    : Besicovitch.gramCertificates_wUpper_27
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:57.774159+00:00
-- url     : https://prove2.me/theorems/dcf1b2e5-f5b1-5990-a010-d3722d04a4b6
-- title:
--   Besicovitch: gram Certificates w Upper 27
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L637-L638
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L637-L638

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_27 :
    (gramCertificates 27).wUpper = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_27
