-- Prove2me | Theorems.hex_ff.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:14.72849+00:00
-- url     : https://prove2.me/theorems/ff508067-9261-5dc9-a574-2572fbfda862
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift h 0be041660da2: P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift h 0be041660da2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift h 0be041660da2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel const Shift h 0be041660da2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L22-L23

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2 (A : HermLine ι) (η : ℝ) (z : (Σ k, ι k) → ℂ) :
    (HermLine.constShift A η).h z = A.h z * Real.exp (-η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«constShift_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_constShift_h_0be041660da2
