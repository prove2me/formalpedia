-- Prove2me | Theorems.hex_fc.hex_80.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d
-- name    : P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:41:49.912395+00:00
-- url     : https://prove2.me/theorems/fc80bcf4-0b4e-5c10-b6bc-b4fe06c3625b
-- title:
--   P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem of mem ann ed6cd613a91d: P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem of mem ann ed6cd613a9
-- statement:
--   The P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem of mem ann ed6cd613a91d construction uses the P2 M Ground Theory Heights  Heights Stacked Exceptional Coordinates smul mem of mem ann ed6cd613a91d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedExcCoords.lean#L24-L30

import Mathlib
import Definitions.hex_dd.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChart
import Definitions.hex_28.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcResidueExists
import Definitions.hex_64.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix StackedExceptionalFirstGeometric
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalCoordinates
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
variable {F F' : HermLattice K i}

theorem P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {μ : 𝓞 K} (hμ : μ ∈ ann F'.lattice y)
    {x : Fin i → K} (hx : x ∈ F.lattice) : μ • x ∈ F'.lattice := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StackedExceptionalCoordinates».«smul_mem_of_mem_ann» := P2M_GroundTheory_Heights__Heights_StackedExceptionalCoordinates_smul_mem_of_mem_ann_ed6cd613a91d
