-- Prove2me | Theorems.hex_e8.hex_2d.Thm_UpperTheory_Top_supplyChi
-- name    : UpperTheory.Top.supplyChi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:09:31.135484+00:00
-- url     : https://prove2.me/theorems/e82d376b-2018-5a1c-8cbb-89ba1d21d1df
-- title:
--   Top: supply Chi
-- statement:
--   The Top construction uses the supply Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/SupplyChi.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/SupplyChi.lean#L8-L16

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_e8.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_1f.hex_c9.Def_Development_AutomorphicArithmetic_CharacterBoxes_SupplyChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX UpperTheory.Top

theorem UpperTheory.Top.supplyChi :
    ∀ ψ : PChar, VWinAt ψ 401 → HostExW (3 / 2) (GChi ψ).req := by sorry
