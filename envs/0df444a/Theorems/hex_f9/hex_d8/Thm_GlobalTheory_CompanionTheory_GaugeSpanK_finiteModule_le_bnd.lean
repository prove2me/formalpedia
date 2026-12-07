-- Prove2me | Theorems.hex_f9.hex_d8.Thm_GlobalTheory_CompanionTheory_GaugeSpanK_finiteModule_le_bnd
-- name    : GlobalTheory.CompanionTheory.GaugeSpanK.finiteModule_le_bnd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:22.313555+00:00
-- url     : https://prove2.me/theorems/f9d8c342-4ada-52de-973c-fffa7253ae38
-- title:
--   Gauge Span K: finite Module le bnd
-- statement:
--   The Gauge Span K construction uses the finite Module le bnd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaugeSmul.lean#L51-L57

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.GaugeSpanK.finiteModule_le_bnd (a : IdeleGroup K) : IdeleGroup.finiteModule a ≤ bnd (a : 𝔸[K]).2 := by sorry
