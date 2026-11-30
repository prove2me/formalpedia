-- Prove2me | Theorems.hex_ec.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_ne_zero_0c7ac6f83274
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_ne_zero_0c7ac6f83274
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:22.827721+00:00
-- url     : https://prove2.me/theorems/ec52f2c0-87e0-5506-9f58-dcd798bbdd70
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Value At ne zero 0c7ac6f83274: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Value At ne zero 0c7ac6f83274
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Value At ne zero 0c7ac6f83274 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Dense is Value At ne zero 0c7ac6f83274 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagDense.lean#L32-L39

import Mathlib
import Definitions.hex_23.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLine
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_aa.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineAlt
import Definitions.hex_ba.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineTer
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Definitions.hex_0b.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_MCoordIdealGenericPointEq
import Definitions.hex_8f.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagDense
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_ne_zero_0c7ac6f83274 (hgen : ∀ f : MRing ι, eval z (map (Int.castRingHom ℂ) f) = 0 → f ∈ mCoordIdeal y)
    {s : Ω} {v : ℂ} (hv : IsValueAt y s z v) (hs : s ≠ 0) : v ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagDense».«isValueAt_ne_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagDense_isValueAt_ne_zero_0c7ac6f83274
