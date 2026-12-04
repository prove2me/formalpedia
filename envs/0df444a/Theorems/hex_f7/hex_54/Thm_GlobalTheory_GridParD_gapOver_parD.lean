-- Prove2me | Theorems.hex_f7.hex_54.Thm_GlobalTheory_GridParD_gapOver_parD
-- name    : GlobalTheory.GridParD.gapOver_parD
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:24.486916+00:00
-- url     : https://prove2.me/theorems/f7546c30-4d60-5f5e-b0d3-140d07a46eb8
-- title:
--   Grid Par D: gap Over par D
-- statement:
--   The Grid Par D construction uses the gap Over par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L151-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L151-L166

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

theorem GlobalTheory.GridParD.gapOver_parD (i j : ℕ) {h : ℚ} (h0 : 0 ≤ h) (hnear : G.NearMid)
    (hB1 : ∀ q, 2 ≤ q → q ≤ G.k → -(G.b 1 : ℚ) < G.v q)
    (heb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → ((G.t : ℚ) + 3) / 2 ≤ G.b (l + 1) - G.e l)
    (hbb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → h < (G.b (l + 1) : ℚ) - G.b l) (hga : h + G.s + 2 ≤ G.ga) :
    GapOver (G.parD i j) h := by sorry
