-- Prove2me | Theorems.hex_e6.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_ratio_eq_segre_31c6215d843d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_ratio_eq_segre_31c6215d843d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:26:55.208134+00:00
-- url     : https://prove2.me/theorems/e6785f97-c4ea-5a66-bd61-5fd290353d61
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic ratio eq segre 31c6215d843d: P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic ratio eq segre 31c6215d843d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic ratio eq segre 31c6215d843d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Segre Arithmetic ratio eq segre 31c6215d843d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegreArith.lean#L22-L31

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_ratio_eq_segre_31c6215d843d (y : (Σ k, ι k) → Ω) (c : (k : K) → ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (k : K) (i : ι k) :
    y ⟨k, i⟩ / y ⟨k, c k⟩ =
      segreCoords y ⟨(), Function.update c k i⟩ / segreCoords y ⟨(), c⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SegreArithmetic».«ratio_eq_segre» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SegreArithmetic_ratio_eq_segre_31c6215d843d
