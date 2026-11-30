-- Prove2me | Theorems.hex_e9.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_locLen_quot_eq_zero_c90823dae75d
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_locLen_quot_eq_zero_c90823dae75d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:20.92019+00:00
-- url     : https://prove2.me/theorems/e9c57c46-4b36-5232-b01d-448bfc30e5ed
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective loc Len quot eq zero c90823dae75d: P2 M Ground Theory Heights  Heights Vertical Point Surjective loc Len quot eq zero c90823dae75d
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective loc Len quot eq zero c90823dae75d construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective loc Len quot eq zero c90823dae75d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L229-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L229-L245

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_locLen_quot_eq_zero_c90823dae75d {R : Type*} [CommRing R] (m : Ideal R) [m.IsPrime] {a : R} (ha : a ∉ m) :
    locLen m (R ⧸ Ideal.span {a}) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«locLen_quot_eq_zero» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_locLen_quot_eq_zero_c90823dae75d
