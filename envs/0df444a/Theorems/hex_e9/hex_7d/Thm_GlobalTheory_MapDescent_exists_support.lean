-- Prove2me | Theorems.hex_e9.hex_7d.Thm_GlobalTheory_MapDescent_exists_support
-- name    : GlobalTheory.MapDescent.exists_support
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:52:41.070191+00:00
-- url     : https://prove2.me/theorems/e97d43bf-0371-5e14-b513-29ae6c0373fd
-- title:
--   Map Descent: exists support
-- statement:
--   The Map Descent construction uses the exists support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L71-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenerators.lean#L71-L87

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenerators
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.MapDescent

theorem GlobalTheory.MapDescent.exists_support {A B M : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]
    (t : B ⊗[A] M) : ∃ T : Set B, T.Finite ∧ ∀ (A' : Type) [CommRing A'] (g : A' →+* B) (M' : Type) [AddCommGroup M']
      [Module A' M'] (l : M' →ₛₗ[g] B ⊗[A] M), (∀ y, ∃ z, l z = 1 ⊗ₜ y) → T ⊆ Set.range g → ∃ z, l z = t := by sorry
