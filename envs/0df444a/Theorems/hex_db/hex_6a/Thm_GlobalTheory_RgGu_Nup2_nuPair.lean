-- Prove2me | Theorems.hex_db.hex_6a.Thm_GlobalTheory_RgGu_Nup2_nuPair
-- name    : GlobalTheory.RgGu.Nup2.nuPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T00:38:39.185865+00:00
-- url     : https://prove2.me/theorems/db6a821c-5d98-5ab1-bdc4-2fa8bfd48dfc
-- title:
--   Nup2: nu Pair
-- statement:
--   The Nup2 construction uses the nu Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/NuPairInjectivity/NuPair.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GenericUnitaryGL/NuPairInjectivity/NuPair.lean#L10-L15

import Mathlib
import Definitions.hex_67.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_DerivSub
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_28.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NuPairOfDerivativesJacquetStatement
import Definitions.hex_5d.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JmThetaHoldsStatement
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_8c.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_NuPair
import Theorems.hex_17.hex_e6.Thm_GlobalTheory_CompanionTheory_BZNuPairAsm_nuPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RgGu GlobalTheory.RgGu.Nup2

theorem GlobalTheory.RgGu.Nup2.nuPair : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.BZSeg.NuPair k := by sorry
