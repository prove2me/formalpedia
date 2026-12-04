-- Prove2me | Theorems.hex_dc.hex_76.Thm_GlobalTheory_CompanionTheory_Mem_isGramOf_jFrame_one
-- name    : GlobalTheory.CompanionTheory.Mem.isGramOf_jFrame_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:47.215974+00:00
-- url     : https://prove2.me/theorems/dc76ea92-2c19-564d-839f-4cd66744e63d
-- title:
--   Mem: is Gram Of j Frame one
-- statement:
--   The Mem construction uses the is Gram Of j Frame one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L179-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndefiniteSideRowLatticeAdopted.lean#L179-L189

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3

theorem GlobalTheory.CompanionTheory.Mem.isGramOf_jFrame_one [NumberField K] [StarRing K] {n : ℕ} (σ : K →+* ℂ)
    (hσ : ∀ a, σ (star a) = starRingEnd ℂ (σ a)) :
    IsGramOf σ (jFrame σ (1 : Matrix (Fin n) (Fin n) ℂ)) 1 := by sorry
