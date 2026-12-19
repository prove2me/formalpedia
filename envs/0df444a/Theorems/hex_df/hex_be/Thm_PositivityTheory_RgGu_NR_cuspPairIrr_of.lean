-- Prove2me | Theorems.hex_df.hex_be.Thm_PositivityTheory_RgGu_NR_cuspPairIrr_of
-- name    : PositivityTheory.RgGu.NR.cuspPairIrr_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:39:27.723746+00:00
-- url     : https://prove2.me/theorems/dfbe2fbf-2679-524b-8097-d3bac1d6e8b8
-- title:
--   NR: cusp Pair Irr of
-- statement:
--   The NR construction uses the cusp Pair Irr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/CuspPair.lean#L34-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/ComplementarySeries/CuspPair.lean#L34-L54

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e1.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalPairSubGeneric
import Definitions.hex_7e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReducibleCuspidalPairNongenericSubquotientStatement
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_d8.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_CuspPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg Zc
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open CuspPair

theorem PositivityTheory.RgGu.NR.cuspPairIrr_of (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (h : GlobalTheory.BZSeg.NuPair k) : GlobalTheory.BZSeg.CuspPairIrr k := by sorry
