-- Prove2me | Theorems.hex_df.hex_b2.Thm_Formalism_L2_Col_twAnPhi_inj
-- name    : Formalism.L2.Col.twAnPhi_inj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:20:59.267257+00:00
-- url     : https://prove2.me/theorems/dfb270b4-97e6-5d49-b6d9-1a5b123efbed
-- title:
--   Col: tw An Phi inj
-- statement:
--   The Col construction uses the tw An Phi inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L289-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L289-L293

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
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
variable {E K : Type} [Field E] [CharZero E] [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.Col.twAnPhi_inj {q A : ℕ} (hq : (q : E) ≠ 0) : Function.Injective (twAnPhi (E := E) q A) := by sorry
