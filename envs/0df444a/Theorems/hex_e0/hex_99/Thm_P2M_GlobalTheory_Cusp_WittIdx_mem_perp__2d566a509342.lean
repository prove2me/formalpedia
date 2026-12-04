-- Prove2me | Theorems.hex_e0.hex_99.Thm_P2M_GlobalTheory_Cusp_WittIdx_mem_perp__2d566a509342
-- name    : P2M_GlobalTheory_Cusp_WittIdx_mem_perp__2d566a509342
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:23:59.141915+00:00
-- url     : https://prove2.me/theorems/e0996bfc-741c-5d18-8401-27bbc03dc455
-- title:
--   P2 M Global Theory Cusp Witt Idx mem perp  2d566a509342: P2 M Global Theory Cusp Witt Idx mem perp  2d566a509342
-- statement:
--   The P2 M Global Theory Cusp Witt Idx mem perp  2d566a509342 construction uses the P2 M Global Theory Cusp Witt Idx mem perp  2d566a509342 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIndexAddOfIsWittLower.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WittIndexAddOfIsWittLower.lean#L14-L15

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIndexAddOfIsWittLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp)
open Module
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.WittIdx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : Formalism.BasicNotions.HSpace E}

theorem P2M_GlobalTheory_Cusp_WittIdx_mem_perp__2d566a509342 {W : Submodule E V.V} {y : V.V} : y ∈ perp V W ↔ ∀ x ∈ W, V.hT x y = 0 := by sorry

alias «GlobalTheory».«Cusp».«WittIdx».«mem_perp'» := P2M_GlobalTheory_Cusp_WittIdx_mem_perp__2d566a509342
