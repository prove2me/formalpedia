-- Prove2me | Theorems.hex_fe.hex_96.Thm_GlobalTheory_DegCnt_WnLat_pr_II
-- name    : GlobalTheory.DegCnt.WnLat.pr_II
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:56:48.500186+00:00
-- url     : https://prove2.me/theorems/fe9608f1-8d06-43e8-91eb-29436a342e56
-- title:
--   Wn Lat: pr II
-- statement:
--   The Wn Lat construction uses the pr II property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularTraceOnMiddleSpaceLift.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnimodularTraceOnMiddleSpaceLift.lean#L30-L31

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularTraceOnMiddleSpaceLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
noncomputable section
open Formalism.HermitianLatticeCounting.P
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.WnLat
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)

theorem GlobalTheory.DegCnt.WnLat.pr_II {x : V} (hx : x ∈ II N.F N.F') : pr N x = 0 := by sorry
