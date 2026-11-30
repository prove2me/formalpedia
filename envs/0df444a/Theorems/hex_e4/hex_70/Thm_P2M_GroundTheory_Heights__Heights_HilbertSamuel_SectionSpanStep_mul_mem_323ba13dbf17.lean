-- Prove2me | Theorems.hex_e4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:58.481059+00:00
-- url     : https://prove2.me/theorems/e470ad78-a2e0-572b-ab45-1429bc08b18d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step mul mem 323ba13dbf17: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step mul mem 323ba13dbf17
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step mul mem 323ba13dbf17 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Span Step mul mem 323ba13dbf17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSpanStep.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionSpanStep.lean#L17-L30

import Mathlib
import Definitions.hex_01.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSpanStep
import Definitions.hex_e9.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSpanStepHomog
import Definitions.hex_1e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSerreGraded
import Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionSpanStep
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionSpanStep
variable {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n j : ℕ} {s t : Ω} (hs : s ∈ chartLat y a n)
    (ht : t ∈ chartLat y a j) : s * t ∈ chartLat y a (n + j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionSpanStep».«mul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17
