-- Prove2me | Theorems.hex_e8.hex_52.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RPfVal_piG_mul_bar
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal.piG_mul_bar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:58.25988+00:00
-- url     : https://prove2.me/theorems/e85295e5-f2d7-59c1-a41c-f34bb2898a8c
-- title:
--   RPf Val: pi G mul bar
-- statement:
--   The RPf Val construction uses the pi G mul bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RPfVal.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/RPfVal.lean#L71-L76

import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Pj.Crude Formalism.MainNotions.ModuliIntegralCharts.H1
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
variable {D : D7} {j : ℕ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.RPfVal.piG_mul_bar (EX : ErrX D) (i : Fin 2) :
    EX.piG i * piBarO EX i = ((D.host.g i : ℕ) : 𝓞 D.host.E) := by sorry
