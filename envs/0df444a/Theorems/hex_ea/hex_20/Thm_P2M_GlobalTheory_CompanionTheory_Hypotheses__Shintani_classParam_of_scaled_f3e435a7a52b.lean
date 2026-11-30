-- Prove2me | Theorems.hex_ea.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classParam_of_scaled_f3e435a7a52b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classParam_of_scaled_f3e435a7a52b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:21.606054+00:00
-- url     : https://prove2.me/theorems/ea206df3-24e2-49ed-8d3c-9d78ff4e2beb
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani class Param of scaled f3e435a7a52b: P2 M Global Theory Companion Theory Hypotheses  Shintani class Param of scaled f3e435a7a52b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani class Param of scaled f3e435a7a52b construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani class Param of scaled f3e435a7a52b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L249-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L249-L343

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classParam_of_scaled_f3e435a7a52b [IsTotallyReal F] {𝔣 𝔞 𝔟 : Ideal (𝓞 F)} {x₀ : 𝓞 F} (h𝔟 : 𝔟 ≠ ⊥) (hx0 : x₀ ≠ 0) (hx1 : x₀ - 1 ∈ 𝔣)
    (hxp : TotPos F (x₀ : F)) (hab : 𝔞 * 𝔟 = Ideal.span {x₀}) {ι : Type} [Fintype ι] {r : ι → ℕ} {w : ∀ c, Fin (r c) → 𝓞 F}
    (hdom : IsConeDomain 𝔣 r (fun c i => (w c i : F))) (hwb : ∀ c i, w c i ∈ 𝔟) (hwf : ∀ c i, w c i ∈ 𝔣) :
    ∃ (J : Type) (_ : Fintype J) (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F), ClassParam 𝔣 𝔞 𝔟 r' y v' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«classParam_of_scaled» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_classParam_of_scaled_f3e435a7a52b
