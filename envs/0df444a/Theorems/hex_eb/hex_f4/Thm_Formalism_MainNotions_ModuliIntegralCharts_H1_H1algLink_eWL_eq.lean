-- Prove2me | Theorems.hex_eb.hex_f4.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_eWL_eq
-- name    : Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.eWL_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:12:31.099167+00:00
-- url     : https://prove2.me/theorems/ebf4a405-fdfa-5b80-97ee-bcd7feb5894c
-- title:
--   H1alg Link: e WL eq
-- statement:
--   The H1alg Link construction uses the e WL eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/SpanResCharNeBot.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/GeneratorPowers/SpanResCharNeBot.lean#L45-L48

import Definitions.hex_78.hex_08.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RStatement
import Definitions.hex_b6.hex_76.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GCorSt
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink
open Formalism.L2.Pj.Crude
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))

theorem Formalism.MainNotions.ModuliIntegralCharts.H1.H1algLink.eWL_eq : eWL K la = ramOverZ la := by sorry
