-- Prove2me | Theorems.hex_e7.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_rsmul_chart_f7a73590be04
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_rsmul_chart_f7a73590be04
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:16.046623+00:00
-- url     : https://prove2.me/theorems/e7ecd545-e47e-5e4a-8025-07807f991c79
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit levi rsmul chart f7a73590be04: P2 M Ground Theory Heights  Heights Analytic Limit levi rsmul chart f7a73590be04
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit levi rsmul chart f7a73590be04 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit levi rsmul chart f7a73590be04 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBoundingKaehler.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBoundingKaehler.lean#L15-L28

import Mathlib
import Definitions.hex_f3.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PKaehlerBound
import Definitions.hex_ef.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StBoundingKaehler
import Definitions.hex_6b.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBoundingKaehler
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi levi_zero levi_add_smul)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_rsmul_chart_f7a73590be04 (A : FinHolAtlas D X) (P : LocPot X) (hP : IsPotential A P) (a : ℝ)
    (x : X) (k : Fin A.n) (y : Fin D → ℂ)
    (hy : y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' P.U x) (w : Fin D → ℂ) :
    levi ((P.rsmul a).φ x ∘ (A.chart k).symm) y w = a * levi (P.φ x ∘ (A.chart k).symm) y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«levi_rsmul_chart» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_rsmul_chart_f7a73590be04
