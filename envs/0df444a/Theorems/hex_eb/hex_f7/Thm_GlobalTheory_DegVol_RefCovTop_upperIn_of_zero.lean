-- Prove2me | Theorems.hex_eb.hex_f7.Thm_GlobalTheory_DegVol_RefCovTop_upperIn_of_zero
-- name    : GlobalTheory.DegVol.RefCovTop.upperIn_of_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:48:30.896314+00:00
-- url     : https://prove2.me/theorems/ebf7f9a2-7d04-5acd-b2ef-036c528ec722
-- title:
--   Ref Cov Top: upper In of zero
-- statement:
--   The Ref Cov Top construction uses the upper In of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealFrameAutomorphismUnitriangularRowsCoords.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealFrameAutomorphismUnitriangularRowsCoords.lean#L13-L17

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_b5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueCommonStabilizerEqRadicalLeviMap
import Definitions.hex_d8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealFrameAutomorphismUnitriangularRowsCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCovTop

theorem GlobalTheory.DegVol.RefCovTop.upperIn_of_zero {r : ℕ} (β : Fin r → ℕ) : upperIn β 0 = 1 := by sorry
