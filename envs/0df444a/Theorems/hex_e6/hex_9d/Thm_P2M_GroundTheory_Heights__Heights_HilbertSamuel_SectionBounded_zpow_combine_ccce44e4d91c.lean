-- Prove2me | Theorems.hex_e6.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_zpow_combine_ccce44e4d91c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_zpow_combine_ccce44e4d91c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:39.986793+00:00
-- url     : https://prove2.me/theorems/e69d0322-3da4-56df-bd97-127bc9402e5c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded zpow combine ccce44e4d91c: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded zpow combine ccce44e4d91c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded zpow combine ccce44e4d91c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded zpow combine ccce44e4d91c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L222-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBounded.lean#L222-L229

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_c6.hex_2e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PSectionBoundedCountable
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_zpow_combine_ccce44e4d91c {F : Type*} [Field F] {x : F} (hx : x ≠ 0) {du dw N D : ℕ} {a : ℤ}
    (hw : (dw : ℤ) = a + N) (hle : du + dw ≤ D) :
    x ^ du * x ^ N * x ^ (D - (du + dw)) = x ^ (-a) * x ^ D := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBounded».«zpow_combine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_zpow_combine_ccce44e4d91c
