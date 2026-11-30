-- Prove2me | Theorems.hex_f1.hex_18.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:32:22.534364+00:00
-- url     : https://prove2.me/theorems/f118a26c-5c6b-5a40-b26b-056ee1eaf0e9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech loc Part lift Of LE 0696e274e3f4: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech loc Part lift Of LE 0696e274e3f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech loc Part lift Of LE 0696e274e3f4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech loc Part lift Of LE 0696e274e3f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L185-L191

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4 {T T' : Submonoid (MRingOver ℚ ι)} (h : T ≤ T') {b : K → ℤ}
    {x : LocalizedModule T (MRingOver ℚ ι ⧸ idealOver y ℚ)}
    (hx : x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T b) :
    LocalizedModule.liftOfLE T T' h x ∈ KH.locPart ι (KH.quotPart ℚ (idealOver y ℚ)) T' b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«locPart_liftOfLE» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_locPart_liftOfLE_0696e274e3f4
