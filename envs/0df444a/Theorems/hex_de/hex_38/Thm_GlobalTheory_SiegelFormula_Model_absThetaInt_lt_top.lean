-- Prove2me | Theorems.hex_de.hex_38.Thm_GlobalTheory_SiegelFormula_Model_absThetaInt_lt_top
-- name    : GlobalTheory.SiegelFormula.Model.absThetaInt_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:34:39.081112+00:00
-- url     : https://prove2.me/theorems/de38a622-d6e6-59fe-be8e-d02981d81005
-- title:
--   Model: abs Theta Int lt top
-- statement:
--   The Model construction uses the abs Theta Int lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L130-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/FirstClauseRankZero.lean#L130-L134

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}

theorem GlobalTheory.SiegelFormula.Model.absThetaInt_lt_top (H : GlobalTheory.Published.WeilSiegelFormulaUnitary) (A B : HSp D) (m : Measure (GA D B)) [m.IsHaarMeasure]
    (hA : 1 ≤ A.rank) (h : 2 * A.rank < B.rank) {d : ℕ} (ε : Module.Basis (Fin d) D.host.F D.host.E)
    (φ : WeilM.schA D.host.F (Fin B.rank × Fin A.rank × Fin d)) : absThetaInt B m (φ.1 ∘ coord ε) < ⊤ := by sorry
