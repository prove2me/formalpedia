-- Prove2me | Theorems.hex_e8.hex_70.Thm_P2M_GlobalTheory_TameIwahori_PermCell_emb__one_apply_7e6b7c37a189
-- name    : P2M_GlobalTheory_TameIwahori_PermCell_emb__one_apply_7e6b7c37a189
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:56.947319+00:00
-- url     : https://prove2.me/theorems/e870c207-f645-4b1c-8667-7d21eb0c5a02
-- title:
--   P2 M Global Theory Tame Iwahori Perm Cell emb  one apply 7e6b7c37a189: P2 M Global Theory Tame Iwahori Perm Cell emb  one apply 7e6b7c37a189
-- statement:
--   The P2 M Global Theory Tame Iwahori Perm Cell emb  one apply 7e6b7c37a189 construction uses the P2 M Global Theory Tame Iwahori Perm Cell emb  one apply 7e6b7c37a189 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TameIwahoriVectorTwoBlockProductPermValueFirst.lean#L39-L43

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameIwahoriVectorTwoBlockProductPermValueFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.TameIwahori GlobalTheory.TameIwahori.PermCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_TameIwahori_PermCell_emb__one_apply_7e6b7c37a189 {r t : ℕ} (m : GL (Fin r) k) (x y : Fin r ⊕ Fin t) :
    ((emb₂ k (stdSum (rfl : r + t = r + t)) (m, 1) : GL (Fin (r + t)) k) : Matrix (Fin (r + t)) (Fin (r + t)) k)
      (stdSum rfl x) (stdSum rfl y) = fromBlocks (m : Matrix (Fin r) (Fin r) k) 0 0 1 x y := by sorry

alias «GlobalTheory».«TameIwahori».«PermCell».«emb₂_one_apply» := P2M_GlobalTheory_TameIwahori_PermCell_emb__one_apply_7e6b7c37a189
