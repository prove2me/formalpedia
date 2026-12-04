-- Prove2me | Theorems.hex_f7.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_cNu_natW_pos
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cNu_natW_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:16:20.039144+00:00
-- url     : https://prove2.me/theorems/f73a9880-8544-5577-a4d3-df341b751794
-- title:
--   Trace Integrality: c Nu nat W pos
-- statement:
--   The Trace Integrality construction uses the c Nu nat W pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/FockNExtCNu.lean#L33-L42

import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_bf.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockNExtCNu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.cNu_natW_pos (lam : DomWeight n) : 0 < cNu lam.natW := by sorry
