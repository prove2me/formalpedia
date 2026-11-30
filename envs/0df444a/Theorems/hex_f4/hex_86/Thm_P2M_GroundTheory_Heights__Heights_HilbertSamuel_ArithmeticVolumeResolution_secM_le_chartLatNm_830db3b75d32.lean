-- Prove2me | Theorems.hex_f4.hex_86.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_secM_le_chartLatNm_830db3b75d32
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_secM_le_chartLatNm_830db3b75d32
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:17:33.166463+00:00
-- url     : https://prove2.me/theorems/f486926f-2206-5d65-88cf-34ec74cafd12
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution sec M le chart Lat Nm 830db3b75d32: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution sec
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution sec M le chart Lat Nm 830db3b75d32 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Resolution sec M le chart Lat Nm 830db3b75d32 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L53-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AevalMulMemChartRingZ.lean#L53-L64

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_d6.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResVolume
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_3a.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallPacking
import Definitions.hex_df.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AevalMulMemChartRingZ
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeResolution
variable {ι0 : Type} [Fintype ι0]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_secM_le_chartLatNm_830db3b75d32 {Ω : Type} [Field Ω] (y : (Σ _ : Unit, ι0) → Ω) (A : HermLine (fun _ : Unit => ι0))
    (hA : A.a = 1) (τ : ℕ) : secM y (fun _ => τ) ≤ chartLatNm y A.a τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeResolution».«secM_le_chartLatNm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeResolution_secM_le_chartLatNm_830db3b75d32
