-- Prove2me | Theorems.hex_e6.hex_50.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_secFun_eq_zero_8d8e5bd28950
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_secFun_eq_zero_8d8e5bd28950
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:28:00.934107+00:00
-- url     : https://prove2.me/theorems/e6505300-6cc4-45f7-95a5-bbf9244c81b1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index sec Fun eq zero 8d8e5bd28950: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index sec Fun eq zero 8d8e5bd28950
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index sec Fun eq zero 8d8e5bd28950 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Index sec Fun eq zero 8d8e5bd28950 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean#L44-L55

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_secFun_eq_zero_8d8e5bd28950 {x : J → Ω} {f : MvPolynomial J ℚ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hx : aeval x f = 0) {z : J → ℂ} (hz : z ∈ pts (coordIdeal ℤ x)) : secFun f z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiIndex».«secFun_eq_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiIndex_secFun_eq_zero_8d8e5bd28950
