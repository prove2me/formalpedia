-- Prove2me | Theorems.hex_df.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_irreducible_of_count_sizes
-- name    : Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_count_sizes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:41:44.132291+00:00
-- url     : https://prove2.me/theorems/dfb61262-52c5-51b0-a359-7fb29aa34944
-- title:
--   Conc N: irreducible of count sizes
-- statement:
--   The Conc N construction uses the irreducible of count sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L333-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ConcNP.lean#L333-L344

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol

theorem Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_count_sizes : IrreducibleOfCountSizes := by sorry
