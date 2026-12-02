-- Prove2me | Theorems.hex_f4.hex_28.Thm_Besicovitch_gramCertificates_wUpper_22
-- name    : Besicovitch.gramCertificates_wUpper_22
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:09.553541+00:00
-- url     : https://prove2.me/theorems/f428e869-9ee6-52b2-bc62-be1409ff13b6
-- title:
--   Besicovitch: gram Certificates w Upper 22
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L577-L578
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L577-L578

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_22 :
    (gramCertificates 22).wUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_22
