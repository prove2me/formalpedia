-- Prove2me | Theorems.hex_f3.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_defect_pullFS_b44a371ae639
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_defect_pullFS_b44a371ae639
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:10:37.697914+00:00
-- url     : https://prove2.me/theorems/f37cf844-c769-53bf-ae33-701df5ad61b9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective defect pull FS b44a371ae639: P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective defect pull FS b44a37
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective defect pull FS b44a371ae639 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Reduction To Projective defect pull FS b44a371ae639 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L76-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PReductionToProjective.lean#L76-L87

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_de.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegMatAct
import Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
import Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
import Definitions.hex_a6.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionToProjective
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ReductionToProjective

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_defect_pullFS_b44a371ae639 (hPB : ProjectionBounds.Statement) (hTop : TopPullFS.Statement) {D : ℕ} {Ω : Type}
    [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (I : AllFam) (hI : I.IsFamily) (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ) (hfr : IsProjFrame d.x e) (hFS : IsPullFS d.x e d.m) :
    (fun n => hsDefect D (resChi d) (top I d.x d.m D) n -
        (projDeg d.x e : ℝ) * hsDefect D (chiP D) (hhOf I D) n)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ D * Real.log ((n : ℝ) + 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ReductionToProjective».«defect_pullFS» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ReductionToProjective_defect_pullFS_b44a371ae639
