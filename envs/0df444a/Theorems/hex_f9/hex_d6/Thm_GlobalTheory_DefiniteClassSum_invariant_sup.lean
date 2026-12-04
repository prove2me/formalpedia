-- Prove2me | Theorems.hex_f9.hex_d6.Thm_GlobalTheory_DefiniteClassSum_invariant_sup
-- name    : GlobalTheory.DefiniteClassSum.invariant_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:35:24.725597+00:00
-- url     : https://prove2.me/theorems/f9d61085-2afc-5d81-a3e7-eb138674594f
-- title:
--   Definite Class Sum: invariant sup
-- statement:
--   The Definite Class Sum construction uses the invariant sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassSumIntegral.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ClassSumIntegral.lean#L13-L20

import Mathlib
import Definitions.hex_3c.hex_8c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ClassFunctionSumIntegral
import Definitions.hex_7f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFormsFiniteStabilisers
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefiniteClassSum

theorem GlobalTheory.DefiniteClassSum.invariant_sup {G X : Type} [Group G] {A B : Subgroup G} {Φ : G → X} (hA : ∀ k ∈ A, ∀ h, Φ (h * k) = Φ h)
    (hB : ∀ k ∈ B, ∀ h, Φ (h * k) = Φ h) : ∀ k ∈ A ⊔ B, ∀ h, Φ (h * k) = Φ h := by sorry
