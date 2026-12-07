-- Prove2me | Theorems.hex_fd.hex_16.Thm_GlobalTheory_CrisToDR_thetaD_psiA
-- name    : GlobalTheory.CrisToDR.thetaD_psiA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:03.370481+00:00
-- url     : https://prove2.me/theorems/fd16e147-9c95-54ff-ae32-2c8f63f19ecf
-- title:
--   Cris To DR: theta D psi A
-- statement:
--   The Cris To DR construction uses the theta D psi A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodRingEmbeddingProperties.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodRingEmbeddingProperties.lean#L30-L36

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_00.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateDcrisFrobeniusEigen
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnramifiedWittElementEq
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JMemFilPOfApprox
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.MemLoc GlobalTheory.BKReal GlobalTheory.Prism
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.CrisToDR
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CrisToDR.thetaD_psiA (C : Core l) (K : FinExt l) (x : AK K) :
    Per.θD l (psiA C K x) = ((thetaK K x : OC l) : ℂ_[l]) := by sorry
