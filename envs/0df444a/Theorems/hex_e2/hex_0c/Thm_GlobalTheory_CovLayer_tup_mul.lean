-- Prove2me | Theorems.hex_e2.hex_0c.Thm_GlobalTheory_CovLayer_tup_mul
-- name    : GlobalTheory.CovLayer.tup_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:24:18.289851+00:00
-- url     : https://prove2.me/theorems/e20c471b-38bf-5b48-b965-1f4b7298dd00
-- title:
--   Cov Layer: tup mul
-- statement:
--   The Cov Layer construction uses the tup mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLatticeLayerCoverBasisModPow.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLatticeLayerCoverBasisModPow.lean#L47-L49

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_69.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepTupleSpanSaturationBoundStatement
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepTupleRelationMemPowSpanStatement
import Definitions.hex_45.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeExistsPadicBasisStatement
import Definitions.hex_50.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasisStatement
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeStableGaloisRepTupleStatement
import Definitions.hex_f2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeEntriesAndSpanStatement
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceEstimateScaledProductSpanLatticeStatement
import Definitions.hex_14.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeLayerCoverBasisModPow
import Theorems.hex_1f.hex_05.Thm_GlobalTheory_CovRep_tup_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CovLayer
open GlobalTheory.TraceConjugationCover
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CovLayer.tup_mul {Γ : Type} [Group Γ] {a m : ℕ} (ρs : Fin m → (Γ →* GL (Fin a) (Om l))) (g h : Γ) :
    tup ρs (g * h) = tup ρs g * tup ρs h := by sorry
