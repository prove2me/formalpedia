-- Prove2me | Theorems.hex_f9.hex_1f.Thm_GlobalTheory_T_isLattice_sublatticePullbackAlongEmbedding
-- name    : GlobalTheory.T.isLattice_sublatticePullbackAlongEmbedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:43:28.515082+00:00
-- url     : https://prove2.me/theorems/f91fcbf5-b310-55c4-a27d-bd59a79f35af
-- title:
--   T: is Lattice sublattice Pullback Along Embedding
-- statement:
--   The T construction uses the is Lattice sublattice Pullback Along Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLatticeSublatticePullbackAlongEmbeddingStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLatticeSublatticePullbackAlongEmbeddingStatement.lean#L10-L12

import Mathlib
import Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbedding
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_cb.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isLattice_sublatticePullbackAlongEmbedding : ∀ (E : Type) [Field E] [NumberField E] (n n₁ : ℕ) (L : Submodule (𝓞 E) (Fin n → E))
    (ι : Matrix (Fin n) (Fin n₁) E), L.IsLattice E → Function.Injective ι.mulVec → (lowLat ι L).IsLattice E := by sorry
