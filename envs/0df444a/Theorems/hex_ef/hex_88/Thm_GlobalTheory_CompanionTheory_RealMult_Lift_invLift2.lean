-- Prove2me | Theorems.hex_ef.hex_88.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_invLift2
-- name    : GlobalTheory.CompanionTheory.RealMult.Lift.invLift2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:02.31266+00:00
-- url     : https://prove2.me/theorems/ef887e6e-9ec2-50eb-99df-fefe07f3c7fc
-- title:
--   Lift: inv Lift2
-- statement:
--   The Lift construction uses the inv Lift2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L176-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEvaluationOfMemAdjoin.lean#L176-L233

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_17.hex_28.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_RhoSurj
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Lift
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.LK (ev allT)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealMult.Lift.invLift2 {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V} (hE : Pair2 E1 E2)
    (L : Submodule ℂ V) (a : FreeAlgebra ℂ (Lt n)) (hL : ∀ c d, ∀ s ∈ L, (E1 c d + E2 c d) s ∈ L)
    (ha : ∀ c d, ∀ s ∈ L, (E1 c d + E2 c d) (ev2 E1 E2 a s) = ev2 E1 E2 a ((E1 c d + E2 c d) s)) :
    ∃ a', Inv2 a' ∧ ∀ s ∈ L, ev2 E1 E2 a' s = ev2 E1 E2 a s := by sorry
