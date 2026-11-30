-- Prove2me | Theorems.hex_f2.hex_96.Thm_PI_AmpRootHaarW_fm_low
-- name    : PI.AmpRootHaarW.fm_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:12.169128+00:00
-- url     : https://prove2.me/theorems/f2969339-3dd5-5cfe-9e64-55698bc14254
-- title:
--   Amp Root Haar W: fm low
-- statement:
--   The Amp Root Haar W construction uses the fm low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L100-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/MatEqZeroOfSpan.lean#L100-L135

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}

theorem PI.AmpRootHaarW.fm_low (z' : Fin (2 * r + k + 1) → ℂ) (x : Fin (2 * r + k + 1) → ℂ)
    (hx : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → x i = 0) :
    Fm k r z' *ᵥ (fun b : Fin (r + 1) => if h : b.val < r then x (eI k r ⟨b.val, h⟩) else 0) = x := by sorry
