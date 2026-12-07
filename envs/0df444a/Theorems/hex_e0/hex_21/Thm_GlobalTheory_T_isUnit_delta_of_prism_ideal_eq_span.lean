-- Prove2me | Theorems.hex_e0.hex_21.Thm_GlobalTheory_T_isUnit_delta_of_prism_ideal_eq_span
-- name    : GlobalTheory.T.isUnit_delta_of_prism_ideal_eq_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:22:16.380224+00:00
-- url     : https://prove2.me/theorems/e021194b-b8b0-5761-a674-2c2679901d98
-- title:
--   T: is Unit delta of prism ideal eq span
-- statement:
--   The T construction uses the is Unit delta of prism ideal eq span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDeltaOfPrismIdealEqSpanStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDeltaOfPrismIdealEqSpanStatement.lean#L8-L9

import Mathlib
import Definitions.hex_fd.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpan
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_77.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDeltaOfPrismIdealEqSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isUnit_delta_of_prism_ideal_eq_span : ∀ (l : ℕ) [Fact l.Prime] (R : Type) [CommRing R] (B : Obj l R) (d : B.A), B.I = Ideal.span {d} → IsUnit (B.D.δ d) := by sorry
