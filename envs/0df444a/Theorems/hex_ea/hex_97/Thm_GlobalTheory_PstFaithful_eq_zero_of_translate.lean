-- Prove2me | Theorems.hex_ea.hex_97.Thm_GlobalTheory_PstFaithful_eq_zero_of_translate
-- name    : GlobalTheory.PstFaithful.eq_zero_of_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:32:50.480811+00:00
-- url     : https://prove2.me/theorems/ea976da9-e318-5a3d-bb97-1d15ffac0af3
-- title:
--   Pst Faithful: eq zero of translate
-- statement:
--   The Pst Faithful construction uses the eq zero of translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L153-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqZeroOfWdMkPhiDPow.lean#L153-L183

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstFaithful
variable {l : ℕ} [hl : Fact l.Prime] (LL : FinExt l)

theorem GlobalTheory.PstFaithful.eq_zero_of_translate {k L U D : Type} [Field k] [Field L] [Field U] [Algebra k L] [Algebra k U]
    [AddCommGroup D] [Module L D] {m : U →+* End L D} (α : U ⊗[k] L →+* End L D)
    (hα : ∀ c a, α (c ⊗ₜ a) = m c * algebraMap L _ a) (σ : ℕ → U →ₐ[k] U) (φ : ℕ → End L D)
    (hinj : ∀ n, Function.Injective (φ n)) (hφ : ∀ n c, φ n * m c = m (σ n c) * φ n) (e : U ⊗[k] L) (x : D)
    (hx : ∀ n, α e (φ n x) = 0)
    (he : ∀ I : Ideal (U ⊗[k] L), I ≠ ⊤ →
      ∃ n r, r ∉ I ∧ Algebra.TensorProduct.map (σ n) (AlgHom.id k L) r = e) : x = 0 := by sorry
