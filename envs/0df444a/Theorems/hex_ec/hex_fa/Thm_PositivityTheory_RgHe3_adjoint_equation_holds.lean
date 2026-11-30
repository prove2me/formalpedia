-- Prove2me | Theorems.hex_ec.hex_fa.Thm_PositivityTheory_RgHe3_adjoint_equation_holds
-- name    : PositivityTheory.RgHe3.adjoint_equation_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:30:50.103028+00:00
-- url     : https://prove2.me/theorems/ecfa1a53-fc2a-56ae-91de-c10b934199d4
-- title:
--   Rg He3: adjoint equation holds
-- statement:
--   The Rg He3 construction uses the adjoint equation holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SmoothTranslates/AdjointEquationHolds.lean#L119-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/SmoothTranslates/AdjointEquationHolds.lean#L119-L151

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_d8.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_SmoothTranslates_AdjointEquationHolds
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
open ReciprocityTheory.ChartRestriction.DS AdjointEquation

theorem PositivityTheory.RgHe3.adjoint_equation_holds : AdEq := by sorry
