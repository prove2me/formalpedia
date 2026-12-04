-- Prove2me | Theorems.hex_ff.hex_22.Thm_GlobalTheory_GridParD_entries_parD_le
-- name    : GlobalTheory.GridParD.entries_parD_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:49.482663+00:00
-- url     : https://prove2.me/theorems/ff22b78d-ea68-5253-a744-0de0ce142c25
-- title:
--   Grid Par D: entries par D le
-- statement:
--   The Grid Par D construction uses the entries par D le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L47-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L47-L88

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

theorem GlobalTheory.GridParD.entries_parD_le {i j : ℕ} (hi : i < G.m) (hj : j ≤ G.m) (hnear : G.NearMid)
    (hB1 : ∀ q, 2 ≤ q → q ≤ G.k → -(G.b 1 : ℚ) < G.v q)
    (hbe : ∀ l, 1 ≤ l → l ≤ G.m → ((G.t : ℚ) + 3) / 2 ≤ G.e l - G.b l) (hs : (G.s : ℚ) + 2 ≤ G.ga) :
    ∀ x ∈ entries (G.parD i j), x + ((G.s : ℚ) + 1) / 2 ≤ G.cen (G.m - i) := by sorry
