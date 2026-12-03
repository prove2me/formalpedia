-- Prove2me | Theorems.hex_f6.hex_48.Thm_GlobalTheory_AxLemma_norm_taylor_coeff_le
-- name    : GlobalTheory.AxLemma.norm_taylor_coeff_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:33:49.997927+00:00
-- url     : https://prove2.me/theorems/f648a7a0-79ee-54db-bbd2-ac16ed7740ad
-- title:
--   Ax Lemma: norm taylor coeff le
-- statement:
--   The Ax Lemma construction uses the norm taylor coeff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L15-L30

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.AxLemma.norm_taylor_coeff_le (T : Finset K) (x : K) (r : ℝ) (hr : 0 ≤ r) (h : ∀ z ∈ T, ‖z - x‖ ≤ r)
    (q : ℕ) (hq : q ≤ T.card) :
    ‖(hasseDeriv q (∏ z ∈ T, (X - C z))).eval x‖ ≤ r ^ (T.card - q) := by sorry
