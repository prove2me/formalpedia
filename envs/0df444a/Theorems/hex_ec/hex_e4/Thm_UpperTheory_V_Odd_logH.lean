-- Prove2me | Theorems.hex_ec.hex_e4.Thm_UpperTheory_V_Odd_logH
-- name    : UpperTheory.V.Odd.logH
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:02:05.028867+00:00
-- url     : https://prove2.me/theorems/ece45f96-e2ac-5290-b929-430dc8e38ac0
-- title:
--   Odd: log H
-- statement:
--   The Odd construction uses the log H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/LogH.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/OddResidueBounds/LogH.lean#L7-L35

import Definitions.hex_21.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_ZeroMemUnrHom
import Definitions.hex_1d.hex_90.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealCounting_ClassC
import Definitions.hex_ea.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LogDisc
import Definitions.hex_e5.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_OddResidueBounds_LogH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5 UpperTheory.V.Odd

theorem UpperTheory.V.Odd.logH :
    ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 2 ≤ N → Nonempty (E →ₐ[ℚ] CyclotomicField N ℚ) → Real.log (classNumber E) ≤ 3 * Module.finrank ℚ E * Real.log N := by sorry
