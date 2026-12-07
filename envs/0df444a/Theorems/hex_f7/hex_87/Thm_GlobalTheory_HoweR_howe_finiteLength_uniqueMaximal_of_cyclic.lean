-- Prove2me | Theorems.hex_f7.hex_87.Thm_GlobalTheory_HoweR_howe_finiteLength_uniqueMaximal_of_cyclic
-- name    : GlobalTheory.HoweR.howe_finiteLength_uniqueMaximal_of_cyclic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:30:06.461907+00:00
-- url     : https://prove2.me/theorems/f787b77a-01d0-543b-b4f3-3f3d531f6328
-- title:
--   Howe R: howe finite Length unique Maximal of cyclic
-- statement:
--   The Howe R construction uses the howe finite Length unique Maximal of cyclic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthUniqueMaximalOfCyclic.lean#L11-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HoweFiniteLengthUniqueMaximalOfCyclic.lean#L11-L48

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_04.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiPlaceStep
import Definitions.hex_98.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HwSubStableOfComm
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainLengthLeFinrankAddOne
import Definitions.hex_a6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweFiniteLengthUniqueMaximalOfCyclic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR

theorem GlobalTheory.HoweR.howe_finiteLength_uniqueMaximal_of_cyclic : ∀ (T : Type) [Fintype T] [DecidableEq T] (R S : T → ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (a : ∀ w, Mat (R w) (S w) →ₗ[ℂ] Module.End ℂ V), (∀ w, Good (a w)) → (∀ w w', w ≠ w' → ∀ Z Z' v, a w Z (a w' Z' v) = a w' Z' (a w Z v)) → ∀ (C : Submodule ℂ V) (α β α' β' : T → ℂ), (∀ w, QuadMod (a w) (α w) (β w) (α' w) (β' w) C ⊤) → (∀ B : ℚ, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ ∀ μ : ∀ w, Ix (R w) (S w) → ℚ, (∀ w c, |μ w c| ≤ B) → (⨅ w, hwSub (a w) (μ w)) ≤ U ⊔ C) → (∃ (μ : ∀ w, Ix (R w) (S w) → ℚ) (v : V), (∀ w, v ∈ hwSub (a w) (μ w)) ∧ (∀ N : Submodule ℂ V, (∀ w, Stab (a w) N) → C ≤ N → v ∈ N → N = ⊤) ∧ (⨅ w, hwSub (a w) (μ w)) ≤ Submodule.span ℂ {v} ⊔ C) → HoweAlg a C := by sorry
