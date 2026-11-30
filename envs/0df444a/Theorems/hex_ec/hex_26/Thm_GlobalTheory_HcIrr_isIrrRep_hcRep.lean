-- Prove2me | Theorems.hex_ec.hex_26.Thm_GlobalTheory_HcIrr_isIrrRep_hcRep
-- name    : GlobalTheory.HcIrr.isIrrRep_hcRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:59:06.800976+00:00
-- url     : https://prove2.me/theorems/ec26a7a2-b8dd-5909-9f35-c7275519adc5
-- title:
--   Hc Irr: is Irr Rep hc Rep
-- statement:
--   The Hc Irr construction uses the is Irr Rep hc Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrrRepHarishChandraDistinctCuspidalLabels.lean#L185-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIrrRepHarishChandraDistinctCuspidalLabels.lean#L185-L192

import Mathlib
import Definitions.hex_8c.hex_ef.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisConjCentralIdempotent
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_25.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrParIffCuspidalProduct
import Definitions.hex_2b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfIrr
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelTransportEquiv
import Definitions.hex_ef.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTensorBlockExt
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviPiTensorRepresentationIsIrreducibleStatement
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalPiTensorNoBlockUnipotentFixedStatement
import Definitions.hex_1b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspidalFactorAtBlockLeviPiTensorStatement
import Definitions.hex_b8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrrRepHarishChandraDistinctCuspidalLabels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HcIrr
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.DIV Polynomial CategoryTheory
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {r s : ℕ}

theorem GlobalTheory.HcIrr.isIrrRep_hcRep : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r s : ℕ) (b : Fin r → Fin s)
    (lam : ∀ c : Fin s, FDRep ℂ (GL {i // b i = c} K)), Function.Surjective b →
    (∀ c, Simple (lam c) ∧ IsCuspidal K (lam c)) → ∀ (C : LabelConv K) (O : LabelMap K C),
    Function.Injective (fun c => labO O (lam c)) → IsIrrRep (hcRep K b lam) := by sorry
