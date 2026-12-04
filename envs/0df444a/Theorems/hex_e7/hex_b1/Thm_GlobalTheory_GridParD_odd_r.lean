-- Prove2me | Theorems.hex_e7.hex_b1.Thm_GlobalTheory_GridParD_odd_r
-- name    : GlobalTheory.GridParD.odd_r
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:53.240486+00:00
-- url     : https://prove2.me/theorems/e7b1323e-982d-5859-9651-0339b7dbe375
-- title:
--   Grid Par D: odd r
-- statement:
--   The Grid Par D construction uses the odd r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L299-L303

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)

theorem GlobalTheory.GridParD.odd_r : Odd D.R.r := by sorry
