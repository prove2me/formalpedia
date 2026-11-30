-- Prove2me | Theorems.hex_ed.hex_b2.Thm_GlobalTheory_KZ_MeroRoot_nhdsNE_of_codisc
-- name    : GlobalTheory.KZ.MeroRoot.nhdsNE_of_codisc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:53.396821+00:00
-- url     : https://prove2.me/theorems/edb2461e-6570-4e12-893a-fa7faee2602a
-- title:
--   Mero Root: nhds NE of codisc
-- statement:
--   The Mero Root construction uses the nhds NE of codisc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L30-L37

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MeroRoot

theorem GlobalTheory.KZ.MeroRoot.nhdsNE_of_codisc {F G : ℂ → ℂ} (hFG : F =ᶠ[codiscreteWithin Hs] G) {τ : ℂ} (hτ : τ ∈ Hs) :
    F =ᶠ[𝓝[≠] τ] G := by sorry
