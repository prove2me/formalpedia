-- Prove2me | Theorems.hex_e2.hex_a1.Thm_GlobalTheory_SmallPrimeIdeal_smallIdeal_ne_bot
-- name    : GlobalTheory.SmallPrimeIdeal.smallIdeal_ne_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:37:18.786805+00:00
-- url     : https://prove2.me/theorems/e2a1582f-e578-52fc-8f48-d4be616838a2
-- title:
--   Small Prime Ideal: small Ideal ne bot
-- statement:
--   The Small Prime Ideal construction uses the small Ideal ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallIdealNeBot.lean#L102-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallIdealNeBot.lean#L102-L115

import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SmallPrimeIdeal
open NumberField

theorem GlobalTheory.SmallPrimeIdeal.smallIdeal_ne_bot {L : Type} [Field L] [NumberField L] {l : ℕ} [Fact l.Prime]
    (a : L →+* PadicAlgCl l) : smallIdeal a ≠ ⊥ := by sorry
