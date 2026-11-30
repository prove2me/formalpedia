-- Prove2me | Theorems.hex_e9.hex_95.Thm_Formalism_ExponentWindows_down_scalar
-- name    : Formalism.ExponentWindows.down_scalar
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:31:36.375609+00:00
-- url     : https://prove2.me/theorems/e9958f09-ffb3-4450-aaa3-68091b9c0191
-- title:
--   Exponent Windows: down scalar
-- statement:
--   The Exponent Windows construction uses the down scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DescentEstimateDownUp.lean#L265-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DescentEstimateDownUp.lean#L265-L325

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.ExponentWindows.down_scalar {ϖ : O} (hϖ : Irreducible ϖ) {ℓ ell r : ℕ} {p : ℕ → PowerSeries O}
    {H b : ℕ → ℕ} {kind : ℕ → Kind} {V : ℕ → Submodule O (Fin r → O)}
    (hP : DistinguishedFamily ϖ ℓ ell p) (hup : ∀ s < ell, kind s = Kind.up → b s ≤ H s)
    {s₁ : ℕ} (hs₁ : s₁ < ell) (hk₁ : kind s₁ = Kind.down) {y : Fin r → PowerSeries O}
    (hII : II ϖ p H b kind V ell y) (φ : (Fin r → O) →ₗ[O] O) (hφ : ∀ v ∈ V s₁, φ v = 0)
    (d : Fin r → O) (k : ℕ)
    (h₁ : LevelCond ϖ (p s₁) (H s₁) (b s₁) (kind s₁) (V s₁)
      (PowerSeries.C (ϖ ^ k) • y - abelian₂ p H ell • cst d)) :
    ∃ w : PowerSeries O, PowerSeries.C (ϖ ^ k) * w -
      (∏ s ∈ Finset.range ell, p s ^ (if kind s = Kind.up then b s else 0)) *
        PowerSeries.C (φ d) ∈ Ideal.span {p s₁ ^ b s₁} := by sorry
