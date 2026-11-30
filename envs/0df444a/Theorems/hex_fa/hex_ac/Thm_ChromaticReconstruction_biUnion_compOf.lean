-- Prove2me | Theorems.hex_fa.hex_ac.Thm_ChromaticReconstruction_biUnion_compOf
-- name    : ChromaticReconstruction.biUnion_compOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T12:47:27.350656+00:00
-- url     : https://prove2.me/theorems/faac4137-df69-45aa-9ce7-c645f99b4385
-- title:
--   Chromatic Reconstruction: bi Union comp Of
-- statement:
--   The Chromatic Reconstruction construction uses the bi Union comp Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sawan201/First-Derivative-CSF-Reconstruction-for-Proper-Trees/blob/2827a80aba46196bb8a2a25760df548bef0f3e6d/RequestProject/Forest.lean#L59-L68
-- source:
--   https://github.com/sawan201/First-Derivative-CSF-Reconstruction-for-Proper-Trees/blob/2827a80aba46196bb8a2a25760df548bef0f3e6d/RequestProject/Forest.lean#L59-L68

import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_8b.hex_a9.Def_RequestProject_Forest
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {V : Type*} [Fintype V]

theorem ChromaticReconstruction.biUnion_compOf {A B : Set (Sym2 V)} (hAB : A ⊆ B) (x : V) :
    (compOf A x).biUnion (compOf B) = compOf B x := by sorry
