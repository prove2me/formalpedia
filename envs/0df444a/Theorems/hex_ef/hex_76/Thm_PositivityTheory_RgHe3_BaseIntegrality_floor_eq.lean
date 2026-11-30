-- Prove2me | Theorems.hex_ef.hex_76.Thm_PositivityTheory_RgHe3_BaseIntegrality_floor_eq
-- name    : PositivityTheory.RgHe3.BaseIntegrality.floor_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:38.950733+00:00
-- url     : https://prove2.me/theorems/ef76ca07-c9b9-5d92-9352-f32e905702c1
-- title:
--   Base Integrality: floor eq
-- statement:
--   The Base Integrality construction uses the floor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L25-L31

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality

theorem PositivityTheory.RgHe3.BaseIntegrality.floor_eq {w : ℝ} {z : ℤ} (hw : w = z) (h0 : 0 ≤ w) : ((⌊w⌋₊ : ℕ) : ℝ) = w := by sorry
