-- Prove2me | Theorems.hex_f7.hex_bb.Thm_GlobalTheory_Cyc_InvBasis_tendsto_of_le
-- name    : GlobalTheory.Cyc.InvBasis.tendsto_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:40:32.645726+00:00
-- url     : https://prove2.me/theorems/f7bbfe3a-db28-5177-82d7-784fdcc1e89b
-- title:
--   Inv Basis: tendsto of le
-- statement:
--   The Inv Basis construction uses the tendsto of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L234-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantBasis.lean#L234-L239

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis

theorem GlobalTheory.Cyc.InvBasis.tendsto_of_le (x : ℕ → ℝ) (h0 : ∀ n, 0 ≤ x n) (b : ℝ) (hb : 0 < b) (hx : ∀ n, x n ≤ b ^ n) (r : ℝ)
    (hr : 0 < r) (hrb : r < b⁻¹) : Filter.Tendsto (fun k : ℕ => x k * r ^ k) Filter.atTop (nhds 0) := by sorry
