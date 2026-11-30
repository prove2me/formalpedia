-- Prove2me | Theorems.hex_fb.hex_21.Thm_GlobalTheory_CompanionTheory_RealCount_highestWeight_antitone_of_finiteDimensional_stable
-- name    : GlobalTheory.CompanionTheory.RealCount.highestWeight_antitone_of_finiteDimensional_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:04.338754+00:00
-- url     : https://prove2.me/theorems/fb21f4f7-6659-5592-920e-2b4c64231667
-- title:
--   Real Count: highest Weight antitone of finite Dimensional stable
-- statement:
--   The Real Count construction uses the highest Weight antitone of finite Dimensional stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightAntitoneOfFiniteDimensionalStable.lean#L11-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightAntitoneOfFiniteDimensionalStable.lean#L11-L26

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount

theorem GlobalTheory.CompanionTheory.RealCount.highestWeight_antitone_of_finiteDimensional_stable :
    ∀ {n : ℕ} (V : Type) [AddCommGroup V] [Module ℂ V] (Kf : Fin n → Fin n → Module.End ℂ V) (S : Submodule ℂ V)
    (ν : Fin n → ℝ) (v : V), Formalism.REAL.GlRel Kf → FiniteDimensional ℂ S → (∀ a b, ∀ w ∈ S, Kf a b w ∈ S) → v ∈ S → v ≠ 0 →
    Formalism.REAL.KHighest (fun _ => true) Kf ν v → Antitone ν := by sorry
