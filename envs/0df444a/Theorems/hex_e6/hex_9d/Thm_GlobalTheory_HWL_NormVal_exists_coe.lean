-- Prove2me | Theorems.hex_e6.hex_9d.Thm_GlobalTheory_HWL_NormVal_exists_coe
-- name    : GlobalTheory.HWL.NormVal.exists_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:32.364648+00:00
-- url     : https://prove2.me/theorems/e69d6daa-d61b-5587-9921-5334c3fc52c0
-- title:
--   Norm Val: exists coe
-- statement:
--   The Norm Val construction uses the exists coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocPrimeVNormalised.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocPrimeVNormalised.lean#L14-L22

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.NormVal
variable {K : Type*} [Field K]

theorem GlobalTheory.HWL.NormVal.exists_coe (v : AddValuation K (WithTop ℚ)) {x : K} (hx : x ≠ 0) :
    ∃ r : ℚ, v x = (r : WithTop ℚ) := by sorry
