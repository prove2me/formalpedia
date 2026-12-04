-- Prove2me | Theorems.hex_eb.hex_c0.Thm_GlobalTheory_T_exists_denominator_of_adelic_lattice
-- name    : GlobalTheory.T.exists_denominator_of_adelic_lattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:28:29.936299+00:00
-- url     : https://prove2.me/theorems/ebc02018-8517-5544-9d30-15400a7229a8
-- title:
--   T: exists denominator of adelic lattice
-- statement:
--   The T construction uses the exists denominator of adelic lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorOfAdelicLatticeStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDenominatorOfAdelicLatticeStatement.lean#L7-L9

import Mathlib
import Definitions.hex_72.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLattice
import Mathlib
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_87.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDenominatorOfAdelicLatticeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_denominator_of_adelic_lattice : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ → ∀ y : (Af E)ˣ,
    ∃ N : ℕ, 0 < N ∧ (∀ x : 𝓞 E, (N : E) * algebraMap (𝓞 E) E x ∈ lattice c y) ∧ ∀ x ∈ lattice c y, IsIntegral ℤ ((N : E) * x) := by sorry
