-- Prove2me | Theorems.hex_ef.hex_9e.Thm_GlobalTheory_TaylorShift_small_pow_mul
-- name    : GlobalTheory.TaylorShift.small_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:16:17.532482+00:00
-- url     : https://prove2.me/theorems/ef9e01ae-d415-5a1f-8fa0-238ca523fd5b
-- title:
--   Taylor Shift: small pow mul
-- statement:
--   The Taylor Shift construction uses the small pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L167-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L167-L172

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTaylorShiftFrobeniusTwoVariableCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.TaylorShift
variable {K : Type} [Field K]

theorem GlobalTheory.TaylorShift.small_pow_mul (N : ℕ) (z : K⟦X⟧⟦X⟧) : Small N ((C (X : K⟦X⟧) + X) ^ N * z) := by sorry
