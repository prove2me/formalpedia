-- Prove2me | Theorems.hex_f4.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_segreCoords_div_441841b7ab0e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_segreCoords_div_441841b7ab0e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:18:06.622484+00:00
-- url     : https://prove2.me/theorems/f4388f84-4156-5522-b4b4-9a4ffc10c357
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic segre Coords div 441841b7ab0e: P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic segre Coords div 441841b7ab0e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic segre Coords div 441841b7ab0e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic segre Coords div 441841b7ab0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L18-L20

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
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_segreCoords_div_441841b7ab0e (y : (Σ k, ι k) → Ω) (f c : (k : K) → ι k) :
    segreCoords y ⟨(), f⟩ / segreCoords y ⟨(), c⟩ = ∏ k, y ⟨k, f k⟩ / y ⟨k, c k⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SegreArithmetic».«segreCoords_div» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_segreCoords_div_441841b7ab0e
