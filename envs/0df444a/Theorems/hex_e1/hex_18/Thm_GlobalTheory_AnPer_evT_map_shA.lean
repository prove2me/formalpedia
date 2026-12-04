-- Prove2me | Theorems.hex_e1.hex_18.Thm_GlobalTheory_AnPer_evT_map_shA
-- name    : GlobalTheory.AnPer.evT_map_shA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:53:46.686542+00:00
-- url     : https://prove2.me/theorems/e1184bf2-9b8a-5db0-be18-f4f50ecba48f
-- title:
--   An Per: ev T map sh A
-- statement:
--   The An Per construction uses the ev T map sh A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CloseTaylorShift.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CloseTaylorShift.lean#L15-L26

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyShiftMem
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_85.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorShear
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHolomorphicExtOfValues
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSubValueEqSumSqZeroVectorStatement
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTaylorShift
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology TopologicalSpace TensorProduct
open GlobalTheory.AnPer GlobalTheory.PeriodFamily
open GlobalTheory GlobalTheory.AnPer

theorem GlobalTheory.AnPer.evT_map_shA {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {K : Charts F}
    {R : Type} [CommRing R] [Algebra ℂ R] {l : Λ} {k k' : K.K} (h : K.le l k' k) (p : Tot I g) (hp : p ∈ K.W k')
    (y : R ⊗[ℂ] Hol (K.W k)) :
    evT R p hp (Algebra.TensorProduct.map (AlgHom.id ℂ R) (Charts.shA h) y) =
      evT R (F.shift l p) (K.maps h p hp) y := by sorry
