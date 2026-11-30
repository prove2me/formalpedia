-- Prove2me | Theorems.hex_f2.hex_74.Thm_IxMeans_MeansPack_means_a
-- name    : IxMeans.MeansPack.means_a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:21:36.644385+00:00
-- url     : https://prove2.me/theorems/f2748315-5b3a-599b-b836-c1c779764bc0
-- title:
--   Means Pack: means a
-- statement:
--   The Means Pack construction uses the means a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L272-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/PackedMeans/IndexMeans/MeansPf.lean#L272-L297

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)

theorem IxMeans.MeansPack.means_a (h : Rows P) (ha : P.IntermediateScaleBounds) (h6 : P.I6) (hp : P.PrimeSum) :
    (P.T : ℝ) * P.cc ≤ (Ce + 105) * P.LL0 * (P.U + P.E0) + P.T * P.Qcc := by sorry
