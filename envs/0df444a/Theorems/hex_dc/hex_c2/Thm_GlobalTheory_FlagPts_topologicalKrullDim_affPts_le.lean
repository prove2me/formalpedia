-- Prove2me | Theorems.hex_dc.hex_c2.Thm_GlobalTheory_FlagPts_topologicalKrullDim_affPts_le
-- name    : GlobalTheory.FlagPts.topologicalKrullDim_affPts_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T18:29:11.575772+00:00
-- url     : https://prove2.me/theorems/dcc23787-2838-4216-a29e-511b1c67315a
-- title:
--   Flag Pts: topological Krull Dim aff Pts le
-- statement:
--   The Flag Pts construction uses the topological Krull Dim aff Pts le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimAffinePoints.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimAffinePoints.lean#L37-L42

import Mathlib
import Definitions.hex_be.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedFlagsIff
import Definitions.hex_b6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniMatBlockTriangular
import Definitions.hex_76.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimAffinePoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module TopologicalSpace GlobalTheory.FlagPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagPts
open MvPolynomial
variable {k : Type} [Field k] {J : Type}

theorem GlobalTheory.FlagPts.topologicalKrullDim_affPts_le [Fintype J] :
    topologicalKrullDim (AffPts k J) ≤ (Fintype.card J : ℕ) := by sorry
