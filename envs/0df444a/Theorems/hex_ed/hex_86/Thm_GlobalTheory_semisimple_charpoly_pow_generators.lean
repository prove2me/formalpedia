-- Prove2me | Theorems.hex_ed.hex_86.Thm_GlobalTheory_semisimple_charpoly_pow_generators
-- name    : GlobalTheory.semisimple_charpoly_pow_generators
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:41:12.280463+00:00
-- url     : https://prove2.me/theorems/ed866ec1-ca03-48a9-95b3-d3bed82e6c1e
-- title:
--   Global Theory: semisimple charpoly pow generators
-- statement:
--   The Global Theory construction uses the semisimple charpoly pow generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCyclicGeneratorsSeparableMin.lean#L8-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCyclicGeneratorsSeparableMin.lean#L8-L93

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_ae.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCyclicGeneratorsSeparableMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open Polynomial
open GlobalTheory

theorem GlobalTheory.semisimple_charpoly_pow_generators (κ : Type) [Field κ] [IsAlgClosed κ] (G : Type)
    [AddCommGroup G] [Module κ G] [FiniteDimensional κ G] (T : Module.End κ G) (h : κ[X])
    (hm : h.Monic) (hs : h.Separable) (h0 : aeval T h = 0) (N : ℕ)
    (hc : LinearMap.charpoly T = h ^ N) :
    ∃ x : Fin N → G, ∀ v : G, ∃ p : Fin N → κ[X], v = ∑ j, aeval T (p j) (x j) := by sorry
