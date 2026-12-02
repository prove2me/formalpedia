-- Prove2me | Theorems.hex_df.hex_9e.Thm_Besicovitch_gramLambda_pos
-- name    : Besicovitch.gramLambda_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:38.04528+00:00
-- url     : https://prove2.me/theorems/df9e1d0a-163b-5cbb-8b28-f98005fb1c60
-- title:
--   Besicovitch: gram Lambda pos
-- statement:
--   The Besicovitch construction uses the gram Lambda pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L42-L42
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L42-L42

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch

theorem Besicovitch.gramLambda_pos : 0 < gramLambda := by sorry
