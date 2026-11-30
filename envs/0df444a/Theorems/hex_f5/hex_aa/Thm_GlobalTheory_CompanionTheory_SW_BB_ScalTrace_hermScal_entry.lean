-- Prove2me | Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_SW_BB_ScalTrace_hermScal_entry
-- name    : GlobalTheory.CompanionTheory.SW.BB.ScalTrace.hermScal_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T12:03:26.597895+00:00
-- url     : https://prove2.me/theorems/f5aa44e5-7806-4514-b8f5-513d1ed2125e
-- title:
--   Scal Trace: herm Scal entry
-- statement:
--   The Scal Trace construction uses the herm Scal entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ScalarHermitianTraceAndUnit.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ScalarHermitianTraceAndUnit.lean#L11-L15

import Mathlib
import Definitions.hex_43.hex_97.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussQ
import Definitions.hex_e8.hex_aa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ScalarHermitianTraceAndUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB GlobalTheory.CompanionTheory.SW.BB.ScalTrace
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BB NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix

theorem GlobalTheory.CompanionTheory.SW.BB.ScalTrace.hermScal_entry {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (R : Type) [CommRing R] [Algebra F R] (s : R) :
    (hermScal R σ s : Matrix (Fin 1) (Fin 1) (R ⊗[F] E)) 0 0 = algebraMap R (R ⊗[F] E) s := by sorry
