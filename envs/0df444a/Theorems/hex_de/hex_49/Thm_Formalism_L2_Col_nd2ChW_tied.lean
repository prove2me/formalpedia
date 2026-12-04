-- Prove2me | Theorems.hex_de.hex_49.Thm_Formalism_L2_Col_nd2ChW_tied
-- name    : Formalism.L2.Col.nd2ChW_tied
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:44:56.519061+00:00
-- url     : https://prove2.me/theorems/de496a38-1221-549c-984b-1ab0cbd14f97
-- title:
--   Col: nd2 Ch W tied
-- statement:
--   The Col construction uses the nd2 Ch W tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1867-L1872
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainInst.lean#L1867-L1872

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Formalism.L2.Host Formalism.FrobeniusOrbits
variable (LL : Fld) [FiniteDimensional ℚ LL] [Normal ℚ LL] (hLL : cycQ nd2N ≤ LL)

theorem Formalism.L2.Col.nd2ChW_tied (h : ToyHeckeCondition LL hLL) :
    (nd2ChW LL hLL h).Tied (toyComplexEmbedding LL hLL) (fun j τ => ((nd2W LL hLL).row τ).e j) h.choose h.choose_spec.choose := by sorry
