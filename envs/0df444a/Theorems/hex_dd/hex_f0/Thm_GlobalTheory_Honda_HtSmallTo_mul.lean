-- Prove2me | Theorems.hex_dd.hex_f0.Thm_GlobalTheory_Honda_HtSmallTo_mul
-- name    : GlobalTheory.Honda.HtSmallTo.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:28:00.732374+00:00
-- url     : https://prove2.me/theorems/ddf03816-5be2-48bd-af97-3d730cf3b9fb
-- title:
--   Ht Small To: mul
-- statement:
--   The Ht Small To construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L34-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L34-L52

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLe
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.HtSmallTo.mul {a b : ℕ} {f g : K⟦X⟧} (hf : HtSmallTo a f) (hg : HtSmallTo b g) :
    HtSmallTo (a + b) (f * g) := by sorry
