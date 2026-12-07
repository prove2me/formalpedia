-- Prove2me | Theorems.hex_fb.hex_22.Thm_GlobalTheory_CompanionTheory_CutOff_rowGL_eRow
-- name    : GlobalTheory.CompanionTheory.CutOff.rowGL_eRow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:02:25.138644+00:00
-- url     : https://prove2.me/theorems/fb22a0f8-bc8a-578e-8d7c-81ae875f95b7
-- title:
--   Cut Off: row GL e Row
-- statement:
--   The Cut Off construction uses the row GL e Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastRowMulRowGLInv.lean#L150-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LastRowMulRowGLInv.lean#L150-L153

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows
open scoped ContDiff
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CutOff
variable {R : Type} [CommRing R] {k : ℕ}
variable {r : Fin k → R}

theorem GlobalTheory.CompanionTheory.CutOff.rowGL_eRow (hk : 1 ≤ k) : rowGL (eRow R k) = 1 := by sorry
