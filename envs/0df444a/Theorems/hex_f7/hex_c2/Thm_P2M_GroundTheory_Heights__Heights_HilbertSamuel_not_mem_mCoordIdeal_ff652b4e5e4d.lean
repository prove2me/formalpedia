-- Prove2me | Theorems.hex_f7.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_mem_mCoordIdeal_ff652b4e5e4d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_mem_mCoordIdeal_ff652b4e5e4d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:49:52.669153+00:00
-- url     : https://prove2.me/theorems/f7c2d27c-fb2c-4f06-b863-4b516c733aaf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel not mem m Coord Ideal ff652b4e5e4d: P2 M Ground Theory Heights  Heights Hilbert Samuel not mem m Coord Ideal ff652b4e5e4d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel not mem m Coord Ideal ff652b4e5e4d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel not mem m Coord Ideal ff652b4e5e4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfIntegralMul.lean#L40-L46

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_54.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfIntegralMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter NumberField Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_mem_mCoordIdeal_ff652b4e5e4d {y : (Σ k, ι k) → Ω} {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d)
    (h0 : aeval y f ≠ 0) : f ∉ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«not_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_not_mem_mCoordIdeal_ff652b4e5e4d
