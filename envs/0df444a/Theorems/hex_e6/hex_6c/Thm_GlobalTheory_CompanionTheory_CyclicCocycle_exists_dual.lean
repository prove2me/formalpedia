-- Prove2me | Theorems.hex_e6.hex_6c.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_exists_dual
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.exists_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:16:44.437664+00:00
-- url     : https://prove2.me/theorems/e66c414b-78b2-5149-9b7f-13c3fec1519f
-- title:
--   Cyclic Cocycle: exists dual
-- statement:
--   The Cyclic Cocycle construction uses the exists dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L46-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L46-L91

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle

theorem GlobalTheory.CompanionTheory.CyclicCocycle.exists_dual {k E : Type*} [Field k] [Field E] [Algebra k E] {ℓ : ℕ} (σ : E ≃ₐ[k] E)
    (hinj : Set.InjOn (fun i : ℕ => σ ^ i) (Set.Iio ℓ)) (b : Module.Basis (Fin ℓ) k E) :
    ∃ a : Fin ℓ → E, ∀ i : Fin ℓ,
      ∑ j, a j * (σ ^ (i : ℕ)) (b j) = if (i : ℕ) = 0 then 1 else 0 := by sorry
