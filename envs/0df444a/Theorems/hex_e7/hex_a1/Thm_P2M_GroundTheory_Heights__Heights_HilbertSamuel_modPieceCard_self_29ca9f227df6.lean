-- Prove2me | Theorems.hex_e7.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_self_29ca9f227df6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_self_29ca9f227df6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:28:42.046952+00:00
-- url     : https://prove2.me/theorems/e7a141bd-cc0c-5091-a025-719483fdb2c2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card self 29ca9f227df6: P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card self 29ca9f227df6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card self 29ca9f227df6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mod Piece Card self 29ca9f227df6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModule.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/TwoBlockModule.lean#L24-L25

import Mathlib
import Definitions.hex_38.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockCycle
import Definitions.hex_08.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModule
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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_self_29ca9f227df6 (J : Ideal (MRing ι)) (a : K → ℕ) : modPieceCard J J a = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«modPieceCard_self» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_modPieceCard_self_29ca9f227df6
