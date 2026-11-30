-- Prove2me | Theorems.hex_f4.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_secM_le_chartLat_16b9bdf02758
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_secM_le_chartLat_16b9bdf02758
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:19:50.976761+00:00
-- url     : https://prove2.me/theorems/f47ed2c4-def9-5ca9-b475-4e056fc7c8ee
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded sec M le chart Lat 16b9bdf02758: P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded sec M le chart Lat 16b9bdf0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded sec M le chart Lat 16b9bdf02758 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Norm Count Bounded sec M le chart Lat 16b9bdf02758 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CharacterNondegenerate.lean#L46-L56

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e1.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalCoordinates
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormCountBounded
variable {Ω : Type} [Field Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_secM_le_chartLat_16b9bdf02758 (x : Ix κ → Ω) (τ : ℕ) :
    secM (ι := GlobalTheory κ) x (fun _ => τ) ≤ chartLat (ι := GlobalTheory κ) x 1 τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NormCountBounded».«secM_le_chartLat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormCountBounded_secM_le_chartLat_16b9bdf02758
