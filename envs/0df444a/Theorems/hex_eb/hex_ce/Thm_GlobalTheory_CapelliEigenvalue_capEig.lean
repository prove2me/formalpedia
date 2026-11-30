-- Prove2me | Theorems.hex_eb.hex_ce.Thm_GlobalTheory_CapelliEigenvalue_capEig
-- name    : GlobalTheory.CapelliEigenvalue.capEig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:21.472202+00:00
-- url     : https://prove2.me/theorems/ebce0831-afd1-5161-b039-b2f7a383e10a
-- title:
--   Capelli Eigenvalue: cap Eig
-- statement:
--   The Capelli Eigenvalue construction uses the cap Eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliEigenvalueKFiniteDiscreteSeriesCoeff.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliEigenvalueKFiniteDiscreteSeriesCoeff.lean#L100-L102

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_ee.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliTransportUnitaryConjStatement
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerivedStatement
import Definitions.hex_c1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorUnitaryGroupLocalStatement
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliEigenvalueKFiniteDiscreteSeriesCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PI.UpqRep
open GlobalTheory GlobalTheory.CapelliEigenvalue
open PI.UnitaryGroupMassFormula.CapelliEig

theorem GlobalTheory.CapelliEigenvalue.capEig (hK : PI.KFinSmooth) (hD : PI.DSInfCharCap.DSInfCharCap) : PI.CapelliEig.CapEig := by sorry
