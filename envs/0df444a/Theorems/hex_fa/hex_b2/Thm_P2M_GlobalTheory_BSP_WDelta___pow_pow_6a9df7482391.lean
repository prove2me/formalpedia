-- Prove2me | Theorems.hex_fa.hex_b2.Thm_P2M_GlobalTheory_BSP_WDelta___pow_pow_6a9df7482391
-- name    : P2M_GlobalTheory_BSP_WDelta___pow_pow_6a9df7482391
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:21:01.398485+00:00
-- url     : https://prove2.me/theorems/fab2b368-7ee0-556d-ab96-0b9669c10df0
-- title:
--   P2 M Global Theory BSP WDelta   pow pow 6a9df7482391: P2 M Global Theory BSP WDelta   pow pow 6a9df7482391
-- statement:
--   The P2 M Global Theory BSP WDelta   pow pow 6a9df7482391 construction uses the P2 M Global Theory BSP WDelta   pow pow 6a9df7482391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CMemDeltaCommuteLocusSubringOfIsHausdorff.lean#L27-L38

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeltaAddSubMemPowStatement
import Definitions.hex_ce.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CMemDeltaCommuteLocusSubringOfIsHausdorff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.WDelta
variable {l : ℕ} {A : Type} [CommRing A]

theorem P2M_GlobalTheory_BSP_WDelta___pow_pow_6a9df7482391 [hl : Fact l.Prime] (D : Delta l A) (y : A) (n : ℕ) :
    D.δ (y ^ (l ^ n)) ∈ Ideal.span {(l : A)} ^ n := by sorry

alias «GlobalTheory».«BSP».«WDelta».«δ_pow_pow» := P2M_GlobalTheory_BSP_WDelta___pow_pow_6a9df7482391
