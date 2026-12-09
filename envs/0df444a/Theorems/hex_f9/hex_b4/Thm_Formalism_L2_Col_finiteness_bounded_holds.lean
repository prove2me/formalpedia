-- Prove2me | Theorems.hex_f9.hex_b4.Thm_Formalism_L2_Col_finiteness_bounded_holds
-- name    : Formalism.L2.Col.finiteness_bounded_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T06:43:53.522902+00:00
-- url     : https://prove2.me/theorems/f9b4914a-9bb5-5c89-9786-fe95990ee9c9
-- title:
--   Col: finiteness bounded holds
-- statement:
--   The Col construction uses the finiteness bounded holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L402-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwPsi.lean#L402-L402

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_07.hex_42.Def_Formalism_LocalToGlobal_Columns_ChainTwPsi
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
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem Formalism.L2.Col.finiteness_bounded_holds (sharp : Bool) : TwFinQ X Pr R sharp := by sorry
