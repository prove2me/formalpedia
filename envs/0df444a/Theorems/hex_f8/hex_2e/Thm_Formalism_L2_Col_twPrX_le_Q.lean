-- Prove2me | Theorems.hex_f8.hex_2e.Thm_Formalism_L2_Col_twPrX_le_Q
-- name    : Formalism.L2.Col.twPrX_le_Q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T05:45:18.136546+00:00
-- url     : https://prove2.me/theorems/f82e8aaf-8081-5f19-b666-bf329db9c1be
-- title:
--   Col: tw Pr X le Q
-- statement:
--   The Col construction uses the tw Pr X le Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwOk.lean#L55-L61

import Definitions.hex_c2.hex_43.Def_Formalism_LocalToGlobal_Columns_ChainTwL
import Definitions.hex_7c.hex_3f.Def_Formalism_LocalToGlobal_Columns_ChainOneOkF
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.twPrX_le_Q (P : HeightOneSpectrum (𝓞 E)) (q kj n c : ℕ) : Loc.prX (Loc.Cbe (LocE.JQ P q kj n c) 1) ≤ GLint E n P := by sorry
