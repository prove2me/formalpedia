-- Prove2me | Theorems.hex_e8.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_AdaptedEx_dual_frame
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.dual_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:24.274129+00:00
-- url     : https://prove2.me/theorems/e8e0cc77-ebc5-40c7-aa25-c1dd2e89694b
-- title:
--   Adapted Ex: dual frame
-- statement:
--   The Adapted Ex construction uses the dual frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HermitianSignatureBasis.lean#L35-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HermitianSignatureBasis.lean#L35-L65

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_3e.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
variable {E : Type} [Field E] [NumberField E] {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  {ρ : 𝓞 E →+* Module.End K W} {ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)}

theorem GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx.dual_frame [CharZero K] {q : ℕ} {b : Fin q → W} (hb : LinearIndependent K b) {τ : E →+* K}
    (hspan : Submodule.span K (Set.range b) = HT.eigSp ρ τ) :
    ∃ f : Fin q → Module.Dual K W, (∀ x, HT.eigProj ρ τ x = ∑ j, f j x • b j) ∧
      (∀ j j', f j (b j') = if j = j' then 1 else 0) ∧
      ∀ j (c : 𝓞 E), f j ∘ₗ ρ c = τ (c : E) • f j := by sorry
