-- Prove2me | Theorems.hex_e3.hex_7a.Thm_P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d
-- name    : P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:54.564329+00:00
-- url     : https://prove2.me/theorems/e37affac-c039-5a1f-a312-d0a8702c0349
-- title:
--   P2 M Global Theory Split Torus u Mat mul  6db34dd5845d: P2 M Global Theory Split Torus u Mat mul  6db34dd5845d
-- statement:
--   The P2 M Global Theory Split Torus u Mat mul  6db34dd5845d construction uses the P2 M Global Theory Split Torus u Mat mul  6db34dd5845d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L365-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HyperbolicPairSplitTorus.lean#L365-L365

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorInverseModulusProperties
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairSplitTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.FlagMeas GlobalTheory.RealInd
noncomputable section
open GlobalTheory GlobalTheory.SplitTorus
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by sorry

alias «GlobalTheory».«SplitTorus».«uMat_mul'» := P2M_GlobalTheory_SplitTorus_uMat_mul__6db34dd5845d
