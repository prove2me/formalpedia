-- Prove2me | Theorems.hex_f5.hex_2f.Thm_Formalism_L2_Col_twZrExt_apply
-- name    : Formalism.L2.Col.twZrExt_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:04:56.251066+00:00
-- url     : https://prove2.me/theorems/f52f0fa8-fdc0-5366-b1c1-bc68926869c2
-- title:
--   Col: tw Zr Ext apply
-- statement:
--   The Col construction uses the tw Zr Ext apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwZero.lean#L55-L56

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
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
variable {k : Type} [Field k] {n c : ℕ}

theorem Formalism.L2.Col.twZrExt_apply (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) (v : Fin (n + c) → k) :
    twZrExt (c := c) g v = twZrMap g.toLinearMap v := by sorry
