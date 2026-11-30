-- Prove2me | Theorems.hex_e6.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_gfac_4e7c96f84d25
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_gfac_4e7c96f84d25
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:39.078022+00:00
-- url     : https://prove2.me/theorems/e658e8b3-fa45-53a2-a60d-aa18011b6da9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff gfac 4e7c96f84d25: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff gfac 4e7c96f84d25
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff gfac 4e7c96f84d25 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension cont Diff gfac 4e7c96f84d25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L105-L119

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_gfac_4e7c96f84d25 {δ : ℝ} (hδ : 0 < δ) {n : ℕ∞} : ContDiff ℝ n (gfac δ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«contDiff_gfac» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_gfac_4e7c96f84d25
