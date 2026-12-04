-- Prove2me | Theorems.hex_f4.hex_07.Thm_GlobalTheory_PerfdLat_LieTwist_exists_addEquiv
-- name    : GlobalTheory.PerfdLat.LieTwist.exists_addEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:52.548296+00:00
-- url     : https://prove2.me/theorems/f40751ef-20c3-59ee-8b44-7b47ed0dc78e
-- title:
--   Lie Twist: exists add Equiv
-- statement:
--   The Lie Twist construction uses the exists add Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L38-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LLEquivLieTwist.lean#L38-L80

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_8b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveRangeOfCompEqSmul
import Definitions.hex_ee.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSubOneMemJacobson
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LLEquivLieTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector TensorProduct GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
open scoped ChangeOfRings Pointwise
open GlobalTheory GlobalTheory.PerfdLat GlobalTheory.PerfdLat.LieTwist

theorem GlobalTheory.PerfdLat.LieTwist.exists_addEquiv {A R B M L Q : Type} [CommRing A] [CommRing R] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup L] [Module R L] [AddCommGroup Q] [Module R Q] [Module B Q] {θ ψ : A →+* R}
    (hθ : Function.Surjective θ) (hψ : Function.Surjective ψ) (s q : R →+* B) (hq : Function.Surjective q)
    (hs : ∀ a, s (θ a) = q (ψ a)) (hQ : ∀ (r : R) (x : Q), q r • x = r • x)
    (t : M →ₛₗ[θ] L) (ht : Function.Surjective t) (π : M →ₛₗ[ψ] Q) (hπ : Function.Surjective π)
    (lam : L →+ Q) (hl : ∀ m, lam (t m) = π m)
    (hk : ∀ m, π m = 0 → ∃ f, t f = 0 ∧ m - f ∈ RingHom.ker ψ • (⊤ : Submodule A M)) :
    ∃ e : (ModuleCat.extendScalars s).obj (ModuleCat.of R L) ≃+ Q,
      ∀ (r : R) (y : L), e (q r ⊗ₜ[R, s] y) = r • lam y := by sorry
