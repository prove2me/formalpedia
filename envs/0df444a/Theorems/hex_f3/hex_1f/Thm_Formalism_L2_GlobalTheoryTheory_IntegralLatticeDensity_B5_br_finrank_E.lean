-- Prove2me | Theorems.hex_f3.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_E
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_finrank_E
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:19:26.71221+00:00
-- url     : https://prove2.me/theorems/f31f7458-68d7-50f8-87f9-cec7cb152954
-- title:
--   B5: br finrank E
-- statement:
--   The B5 construction uses the br finrank E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/LeadingConstantNeZero.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/PeriodRelations/LeadingConstantNeZero.lean#L36-L38

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_finrank_E (D : D7) :
    Module.finrank ℚ D.host.E = 2 * Module.finrank D.host.K D.host.E := by sorry
