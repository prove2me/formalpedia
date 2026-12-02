-- Prove2me | Theorems.hex_ee.hex_42.Thm_Besicovitch_gramCertificates_wUpper_11
-- name    : Besicovitch.gramCertificates_wUpper_11
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:39.148175+00:00
-- url     : https://prove2.me/theorems/ee42bf11-359e-5995-b5c5-f8f860b2adca
-- title:
--   Besicovitch: gram Certificates w Upper 11
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L445-L446
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L445-L446

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_11 :
    (gramCertificates 11).wUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_11
