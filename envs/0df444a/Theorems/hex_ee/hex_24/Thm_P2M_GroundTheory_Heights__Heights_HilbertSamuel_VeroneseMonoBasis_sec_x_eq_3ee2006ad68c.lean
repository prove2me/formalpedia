-- Prove2me | Theorems.hex_ee.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:20.601552+00:00
-- url     : https://prove2.me/theorems/ee24dbc0-69fa-5e98-8db7-0a4b0443dd10
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis sec x eq 3ee2006ad68c: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis sec x eq 3ee2006ad68c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis sec x eq 3ee2006ad68c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Mono Basis sec x eq 3ee2006ad68c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseMonoBasis.lean#L16-L17

import Mathlib
import Definitions.hex_9b.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsVeroneseChiParts
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_56.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseMonoBasis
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
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseMonoBasis

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c (D n : ℕ) : sec ℤ (Veronese.x D) n = sec ℤ (Veronese.t D) (2 * n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseMonoBasis».«sec_x_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseMonoBasis_sec_x_eq_3ee2006ad68c
