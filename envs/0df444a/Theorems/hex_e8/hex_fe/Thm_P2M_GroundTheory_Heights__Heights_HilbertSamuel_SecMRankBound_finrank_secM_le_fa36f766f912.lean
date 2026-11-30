-- Prove2me | Theorems.hex_e8.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finrank_secM_le_fa36f766f912
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finrank_secM_le_fa36f766f912
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:24:40.4536+00:00
-- url     : https://prove2.me/theorems/e8fe1acc-8734-5d3c-9456-9e71e019e9b0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finrank sec M le fa36f766f912: P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finrank sec M le fa36f766f912
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finrank sec M le fa36f766f912 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sec MRank Bound finrank sec M le fa36f766f912 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L38-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecMRankBound.lean#L38-L81

import Mathlib
import Definitions.hex_d4.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecMRankBound
import Definitions.hex_6c.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenericFibreVar
import Definitions.hex_7b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibreVar
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_c7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDegLTGrowth
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_3d.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PGradedFinite
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_4b.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecMRankBound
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecMRankBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finrank_secM_le_fa36f766f912 [CharZero Ω] (y : (Σ k, ι k) → Ω) (d : K → ℕ) :
    Module.finrank ℤ (secM y d) ≤
      Module.finrank ℚ (NumbersDVR.gradedPiece (KH.genIdeal y) d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SecMRankBound».«finrank_secM_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecMRankBound_finrank_secM_le_fa36f766f912
