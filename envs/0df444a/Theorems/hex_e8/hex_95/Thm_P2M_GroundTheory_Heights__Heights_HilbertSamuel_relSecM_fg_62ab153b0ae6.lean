-- Prove2me | Theorems.hex_e8.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_relSecM_fg_62ab153b0ae6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_relSecM_fg_62ab153b0ae6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:10.913531+00:00
-- url     : https://prove2.me/theorems/e89513f9-3fbf-5b3e-91cc-a26ccda493af
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel rel Sec M fg 62ab153b0ae6: P2 M Ground Theory Heights  Heights Hilbert Samuel rel Sec M fg 62ab153b0ae6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel rel Sec M fg 62ab153b0ae6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel rel Sec M fg 62ab153b0ae6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsRelSecM.lean#L22-L29

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM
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
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_relSecM_fg_62ab153b0ae6 (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (b : K → ℕ) : (relSecM R y b).FG := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«relSecM_fg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_relSecM_fg_62ab153b0ae6
