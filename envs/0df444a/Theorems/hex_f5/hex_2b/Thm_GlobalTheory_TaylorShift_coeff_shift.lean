-- Prove2me | Theorems.hex_f5.hex_2b.Thm_GlobalTheory_TaylorShift_coeff_shift
-- name    : GlobalTheory.TaylorShift.coeff_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:15:54.118914+00:00
-- url     : https://prove2.me/theorems/f52b1839-4c3d-5a39-982b-4e5ce25fb399
-- title:
--   Taylor Shift: coeff shift
-- statement:
--   The Taylor Shift construction uses the coeff shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTaylorShiftFrobeniusTwoVariableCompatible.lean#L84-L86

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
variable {K : Type} [Field K] [CharZero K]

theorem GlobalTheory.TaylorShift.coeff_shift (f : K⟦X⟧) (i : ℕ) :
    coeff i (shift f) = ((i.factorial : K)⁻¹) • (⇑(PowerSeries.derivative K))^[i] f := by sorry
