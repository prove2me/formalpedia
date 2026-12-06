-- Prove2me | Theorems.hex_eb.hex_de.Thm_GlobalTheory_SplitFrameAction_mulVec_of_unitary
-- name    : GlobalTheory.SplitFrameAction.mulVec_of_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:57:23.264074+00:00
-- url     : https://prove2.me/theorems/ebded78a-d54d-558a-8d6a-db39fc5bb261
-- title:
--   Split Frame Action: mul Vec of unitary
-- statement:
--   The Split Frame Action construction uses the mul Vec of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLocalGLExtension.lean#L53-L62

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_eb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLocalGLExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFrameAction
variable {K : Type} [Field K] {n : ℕ}

theorem GlobalTheory.SplitFrameAction.mulVec_of_unitary (G x : GL (Fin n) K) (M' : Matrix (Fin n) (Fin n) K)
    (hU : M'ᵀ * G.1 * x.1 = G.1) (u : Fin n → K) (a : K) (ha : a ≠ 0)
    (hl : (u ᵥ* G.1) ᵥ* x.1 = a • (u ᵥ* G.1)) : M' *ᵥ u = a⁻¹ • u := by sorry
