-- Prove2me | Theorems.hex_f2.hex_62.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAVal_coeff_XX
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.coeff_XX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:26:28.200568+00:00
-- url     : https://prove2.me/theorems/f26217ab-f1f2-51dc-bf3e-4e008cc8be2e
-- title:
--   KAVal: coeff XX
-- statement:
--   The KAVal construction uses the coeff XX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/KillAddVal.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/KillAddVal.lean#L52-L55

import Definitions.hex_e2.hex_ee.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndExp
import Definitions.hex_03.hex_45.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConstantCoeffPolyAdd
import Definitions.hex_9e.hex_0d.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PartialDerivativeExponent
import Definitions.hex_a9.hex_7c.Def_ReciprocityTheory_ReductiveGroups_Models_FiniteGeneration_FiniteGenerationProofs_SolveV
import Definitions.hex_0f.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_KillAddFin
import Definitions.hex_29.hex_02.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_KillAddVal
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal
variable {S : Type} [CommRing S] {N : ℕ}

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.KAVal.coeff_XX (e : Fin 1 × Fin N →₀ ℕ) (s t : Fin 1 × Fin N) :
    coeff e (X s * X t : MvPowerSeries (Fin 1 × Fin N) S) =
      if e = Finsupp.single s 1 + Finsupp.single t 1 then 1 else 0 := by sorry
