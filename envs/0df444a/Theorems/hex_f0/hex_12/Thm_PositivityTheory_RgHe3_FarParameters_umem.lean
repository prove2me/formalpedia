-- Prove2me | Theorems.hex_f0.hex_12.Thm_PositivityTheory_RgHe3_FarParameters_umem
-- name    : PositivityTheory.RgHe3.FarParameters.umem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:02.858229+00:00
-- url     : https://prove2.me/theorems/f012c68b-eb81-58ad-a191-bf8be652b23f
-- title:
--   Far Parameters: umem
-- statement:
--   The Far Parameters construction uses the umem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FarWeightBounds/LargeParameterSqrtBound.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FarWeightBounds/LargeParameterSqrtBound.lean#L28-L29

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_32.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FarWeightBounds_LargeParameterSqrtBound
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
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.FarParameters

theorem PositivityTheory.RgHe3.FarParameters.umem {n : ℕ} {ε : Fin n → Bool} (h : Formalism.REAL.UJ ε) : um h ∈ UJset ε := by sorry
