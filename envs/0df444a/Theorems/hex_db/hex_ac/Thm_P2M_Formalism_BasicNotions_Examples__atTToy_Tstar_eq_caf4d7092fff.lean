-- Prove2me | Theorems.hex_db.hex_ac.Thm_P2M_Formalism_BasicNotions_Examples__atTToy_Tstar_eq_caf4d7092fff
-- name    : P2M_Formalism_BasicNotions_Examples__atTToy_Tstar_eq_caf4d7092fff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:56.91458+00:00
-- url     : https://prove2.me/theorems/dbacd5ac-e10c-5ceb-b989-a61eaff6669d
-- title:
--   P2 M Formalism Basic Notions Examples  at TToy Tstar eq caf4d7092fff: P2 M Formalism Basic Notions Examples  at TToy Tstar eq caf4d7092fff
-- statement:
--   The P2 M Formalism Basic Notions Examples  at TToy Tstar eq caf4d7092fff construction uses the P2 M Formalism Basic Notions Examples  at TToy Tstar eq caf4d7092fff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L232-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/ExampleWeightMiddleEntries.lean#L232-L238

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_08.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleRanksRankComplement
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions NumberField
variable (Tau : Type) [Fintype Tau]
variable (T : ℕ) [hT : Fact T.Prime]

theorem P2M_Formalism_BasicNotions_Examples__atTToy_Tstar_eq_caf4d7092fff : (atTExample Tau T (dstarOf T) (dstarOf_pos T)).Tstar = T := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«atTToy_Tstar_eq» := P2M_Formalism_BasicNotions_Examples__atTToy_Tstar_eq_caf4d7092fff
