-- Prove2me | Theorems.hex_e2.hex_84.Thm_GlobalTheory_T_reduction_completion_blockTri_lowerBlockDet
-- name    : GlobalTheory.T.reduction_completion_blockTri_lowerBlockDet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:52:47.794075+00:00
-- url     : https://prove2.me/theorems/e2846702-d6f8-4914-9cd2-16ebae5ae152
-- title:
--   T: reduction completion block Tri lower Block Det
-- statement:
--   The T construction uses the reduction completion block Tri lower Block Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionCompletionBlockTriLowerBlockDetStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ReductionCompletionBlockTriLowerBlockDetStatement.lean#L10-L11

import Mathlib
import Definitions.hex_57.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionCompletionBlockTriLowerBlockDet
import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReductionCompletionBlockTriLowerBlockDetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2 Formalism.L2.DIV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.reduction_completion_blockTri_lowerBlockDet : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L) (φ : s.v.adicCompletionIntegers (maximalRealSubfield L) →+* kP s.w) (n r : ℕ) (h : GL (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) (g : GL (Fin n) (kP s.w)), (∀ x, φ x = 0 ↔ Valued.v (x : s.v.adicCompletion (maximalRealSubfield L)) < 1) → (∀ a b, ∃ hab : (h : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) a b ∈ s.v.adicCompletionIntegers (maximalRealSubfield L), (g : Matrix (Fin n) (Fin n) (kP s.w)) a b = φ ⟨_, hab⟩) → (g ∈ blockTri (blk2 r) ↔ ∀ a b : Fin n, r ≤ a.val → b.val < r → Valued.v ((h : Matrix (Fin n) (Fin n) (s.v.adicCompletion (maximalRealSubfield L))) a b) < 1) ∧ (g ∈ blockTri (blk2 r) → ∃ hd : NG.detDD s r h ∈ s.v.adicCompletionIntegers (maximalRealSubfield L), ((dBlk (blk2 r) 1 g : (kP s.w)ˣ) : kP s.w) = φ ⟨_, hd⟩) := by sorry
