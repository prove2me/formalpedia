-- Prove2me | Theorems.hex_ff.hex_dd.Thm_GlobalTheory_PrimeToInertia_exists_limit
-- name    : GlobalTheory.PrimeToInertia.exists_limit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:23:39.043747+00:00
-- url     : https://prove2.me/theorems/ffdd26c4-c43a-53ba-96ff-76d0170b3dbf
-- title:
--   Prime To Inertia: exists limit
-- statement:
--   The Prime To Inertia construction uses the exists limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L174-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousAlgebraMapPadicInt.lean#L174-L192

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_4f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCohomologyVanishesOfPrimeToLNormalNoInStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.PrimeToInertia
open GlobalTheory.TameInertiaGen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

theorem GlobalTheory.PrimeToInertia.exists_limit (A : ValuationSubring Ω) {l : ℕ} (hl : l.Prime) {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) :
    ∃ j ∈ primeTo E A l, ∀ C : Set (G E Ω), IsClosed C → (∀ᶠ n in Filter.atTop, σ ^ (l ^ n) ∈ C) → j ∈ C := by sorry
