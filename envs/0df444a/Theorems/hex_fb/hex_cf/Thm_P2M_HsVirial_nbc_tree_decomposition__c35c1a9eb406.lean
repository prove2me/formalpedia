-- Prove2me | Theorems.hex_fb.hex_cf.Thm_P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406
-- name    : P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:27:43.237289+00:00
-- url     : https://prove2.me/theorems/fbcf0470-e7fa-50d9-a667-65611081f8b2
-- title:
--   P2 M Hs Virial nbc tree decomposition  c35c1a9eb406: P2 M Hs Virial nbc tree decomposition  c35c1a9eb406
-- statement:
--   The P2 M Hs Virial nbc tree decomposition  c35c1a9eb406 construction uses the P2 M Hs Virial nbc tree decomposition  c35c1a9eb406 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L511-L532
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L511-L532

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
open Classical

theorem P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406 (x : Sym2 V → Bool) :
    (if (overlapGraph x).Connected then NBC (overlapGraph x) else 0) =
      ∑ T ∈ treeUniverse,
        if T ∈ graphNBCTreeSubsets (overlapGraph x) then 1 else 0 := by sorry

alias «HsVirial».«nbc_tree_decomposition'» := P2M_HsVirial_nbc_tree_decomposition__c35c1a9eb406
