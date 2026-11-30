-- Prove2me | Theorems.hex_e7.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_charZero_of_horizontal_75cc5c279400
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_charZero_of_horizontal_75cc5c279400
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:53.799122+00:00
-- url     : https://prove2.me/theorems/e70d0a1a-14aa-572c-bebf-15bf6fc33a82
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic char Zero of horizontal 75cc5c279400: P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic char Zero of horizontal 75
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic char Zero of horizontal 75cc5c279400 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic char Zero of horizontal 75cc5c279400 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L35-L45

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_1b.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageArith
import Definitions.hex_78.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegreArith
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SegreArithmetic
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
omit [Fintype K] [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_charZero_of_horizontal_75cc5c279400 (y : (Σ k, ι k) → Ω)
    (h : IsHorizontal (mCoordIdeal y)) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SegreArithmetic».«charZero_of_horizontal» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_charZero_of_horizontal_75cc5c279400
