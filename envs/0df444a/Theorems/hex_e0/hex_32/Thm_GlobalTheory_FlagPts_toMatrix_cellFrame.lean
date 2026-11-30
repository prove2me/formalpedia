-- Prove2me | Theorems.hex_e0.hex_32.Thm_GlobalTheory_FlagPts_toMatrix_cellFrame
-- name    : GlobalTheory.FlagPts.toMatrix_cellFrame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T17:54:52.366651+00:00
-- url     : https://prove2.me/theorems/e03239f7-4a37-4cb8-acd8-adb58a13a66c
-- title:
--   Flag Pts: to Matrix cell Frame
-- statement:
--   The Flag Pts construction uses the to Matrix cell Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveCellMap.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveCellMap.lean#L13-L18

import Mathlib
import Definitions.hex_be.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedFlagsIff
import Definitions.hex_b6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniMatBlockTriangular
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveCellMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Module TopologicalSpace
open GlobalTheory GlobalTheory.FlagPts

theorem GlobalTheory.FlagPts.toMatrix_cellFrame {k : Type} [Field k] {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] (b : Frames k V) (u : AffPts k (CellIdx k V)) (i : ι) :
    (b i).toMatrix (cellFrame b u i) = uniMat u i := by sorry
