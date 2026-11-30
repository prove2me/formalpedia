-- Prove2me | Theorems.hex_db.hex_82.Thm_Formalism_L2_Th1_F2_char_basis
-- name    : Formalism.L2.Th1.F2.char_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:44:24.923378+00:00
-- url     : https://prove2.me/theorems/db82c430-9950-5d22-a932-dd5ff6490777
-- title:
--   F2: char basis
-- statement:
--   The F2 construction uses the char basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L164-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean#L164-L184

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.char_basis (L : PeriodPair) (m n : ℤ) :
    F.thetaZeroCharacter L ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) L.ω₁ = -(-1 : ℂ) ^ n ∧
    F.thetaZeroCharacter L ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) L.ω₂ = -(-1 : ℂ) ^ m := by sorry
