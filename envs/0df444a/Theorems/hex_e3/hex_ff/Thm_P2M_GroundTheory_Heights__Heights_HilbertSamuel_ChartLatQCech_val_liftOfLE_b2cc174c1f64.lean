-- Prove2me | Theorems.hex_e3.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_liftOfLE_b2cc174c1f64
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_liftOfLE_b2cc174c1f64
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:32:46.398125+00:00
-- url     : https://prove2.me/theorems/e3ff4004-13a4-52bc-9843-ba7dc4edc38d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val lift Of LE b2cc174c1f64: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val lift Of LE b2cc174c1f64
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val lift Of LE b2cc174c1f64 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech val lift Of LE b2cc174c1f64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L177-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L177-L183

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_liftOfLE_b2cc174c1f64 {T T' : Submonoid (MRingOver ℚ ι)} (h : T ≤ T') (hT' : ∀ t ∈ T', aeval y t ≠ 0)
    (x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)) :
    val y T' (LocalizedModule.liftOfLE T T' h x) = val y T x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«val_liftOfLE» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_val_liftOfLE_b2cc174c1f64
