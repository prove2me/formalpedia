-- Prove2me | Theorems.hex_f3.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_lA
-- name    : GlobalTheory.HeckeFamilyMatrices.HkC.natDegree_lA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:12.27235+00:00
-- url     : https://prove2.me/theorems/f3ebb5cd-e065-5580-b364-0438d24dfbeb
-- title:
--   Hk C: nat Degree l A
-- statement:
--   The Hk C construction uses the nat Degree l A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeOperatorOnCocycleMapsCocycleCoboundaryConj.lean#L34-L34

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC

theorem GlobalTheory.HeckeFamilyMatrices.HkC.natDegree_lA (g : Matrix (Fin 2) (Fin 2) ℤ) : (lA g).natDegree ≤ 1 := by sorry
