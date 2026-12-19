-- Prove2me | Theorems.hex_e9.hex_7d.Thm_UpperTheory_Kd_C7_pPeriod
-- name    : UpperTheory.Kd.C7.pPeriod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:12:35.252789+00:00
-- url     : https://prove2.me/theorems/e97d8f68-86b1-5ae9-815d-6a2ca78a1b1d
-- title:
--   C7: p Period
-- statement:
--   The C7 construction uses the p Period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/Period.lean#L69-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/LangPolynomials/Period.lean#L69-L209

import Definitions.hex_e5.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_FixedIntegersIsUnitOfNotMemPrimeSpan
import Definitions.hex_c6.hex_76.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PLangR
import Definitions.hex_ef.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_DvdOfNormLe
import Definitions.hex_52.hex_e9.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_Period
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col UpperTheory.Kd.C7
open scoped Matrix

theorem UpperTheory.Kd.C7.pPeriod :
    UpperTheory.Kd.C7.SPeriod := by sorry
