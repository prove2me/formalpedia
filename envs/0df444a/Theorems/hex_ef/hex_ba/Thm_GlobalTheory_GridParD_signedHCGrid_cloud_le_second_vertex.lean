-- Prove2me | Theorems.hex_ef.hex_ba.Thm_GlobalTheory_GridParD_signedHCGrid_cloud_le_second_vertex
-- name    : GlobalTheory.GridParD.signedHCGrid_cloud_le_second_vertex
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:23.627802+00:00
-- url     : https://prove2.me/theorems/efba4ec3-3d03-5f27-b5ec-2c2974bfe097
-- title:
--   Grid Par D: signed HCGrid cloud le second vertex
-- statement:
--   The Grid Par D construction uses the signed HCGrid cloud le second vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L32-L35

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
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
variable (G : GridData)

theorem GlobalTheory.GridParD.signedHCGrid_cloud_le_second_vertex {q : ℕ} (h1 : 2 ≤ q) (h2 : q ≤ G.k) : (G.v q : ℚ) ≤ G.v 2 := by sorry
