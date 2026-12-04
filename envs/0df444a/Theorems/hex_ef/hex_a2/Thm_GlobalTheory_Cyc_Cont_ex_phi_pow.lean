-- Prove2me | Theorems.hex_ef.hex_a2.Thm_GlobalTheory_Cyc_Cont_ex_phi_pow
-- name    : GlobalTheory.Cyc.Cont.ex_phi_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:05:16.328415+00:00
-- url     : https://prove2.me/theorems/efa2ed0e-7c8d-57b0-bb12-9d0f87f054d2
-- title:
--   Cont: ex phi pow
-- statement:
--   The Cont construction uses the ex phi pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L251-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicFrobeniusSystemContinuationOpenDisc.lean#L251-L259

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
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
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable (l : ℕ) [hl : Fact l.Prime]
variable (LL : FinExt l)

theorem GlobalTheory.Cyc.Cont.ex_phi_pow (j : ℕ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {a : (↥LL.1)⟦X⟧} (ha : ∃ c, Bd r c a) :
    ∃ c, Bd r c ((phi l ↥LL.1 ^ j) a) := by sorry
