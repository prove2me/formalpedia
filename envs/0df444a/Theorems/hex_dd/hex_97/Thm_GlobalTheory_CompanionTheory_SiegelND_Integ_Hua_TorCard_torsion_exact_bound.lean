-- Prove2me | Theorems.hex_dd.hex_97.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Hua_TorCard_torsion_exact_bound
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.torsion_exact_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:03:45.254301+00:00
-- url     : https://prove2.me/theorems/dd975678-4326-5986-9013-74d610bc6294
-- title:
--   Tor Card: torsion exact bound
-- statement:
--   The Tor Card construction uses the torsion exact bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L11-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorsionCardLeAbsNormPow.lean#L11-L53

import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_99.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorsionCardLeAbsNormPow
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.TorCard.torsion_exact_bound {R A B C : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module R A] [Module R B] [Module R C] (I : Ideal R)
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hfg : ∀ b, g b = 0 → ∃ a, f a = b)
    [Finite {x : A // ∀ a ∈ I, a • x = 0}] [Finite {x : C // ∀ a ∈ I, a • x = 0}] :
    Finite {x : B // ∀ a ∈ I, a • x = 0} ∧
      Nat.card {x : B // ∀ a ∈ I, a • x = 0} ≤
        Nat.card {x : A // ∀ a ∈ I, a • x = 0} * Nat.card {x : C // ∀ a ∈ I, a • x = 0} := by sorry
