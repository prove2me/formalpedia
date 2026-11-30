-- Prove2me | Theorems.hex_dc.hex_73.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_contDiffAt_phi_c229ff7c54de
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_contDiffAt_phi_c229ff7c54de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:06.692176+00:00
-- url     : https://prove2.me/theorems/dc73fe7f-4463-5393-9789-fc8a214db698
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant cont Diff At phi c229ff7c54de: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant cont Diff At phi c229ff7c54de
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant cont Diff At phi c229ff7c54de construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi FSInvariant cont Diff At phi c229ff7c54de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviFSInvariant.lean#L62-L66

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_4e.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviFSInvariant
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviFSInvariant
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_contDiffAt_phi_c229ff7c54de {z : J → ℂ} (hz : sqSum z ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n phi z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviFSInvariant».«contDiffAt_phi» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviFSInvariant_contDiffAt_phi_c229ff7c54de
