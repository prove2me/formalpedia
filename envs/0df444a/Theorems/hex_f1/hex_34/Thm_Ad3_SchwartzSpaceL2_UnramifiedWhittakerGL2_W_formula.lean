-- Prove2me | Theorems.hex_f1.hex_34.Thm_Ad3_SchwartzSpaceL2_UnramifiedWhittakerGL2_W_formula
-- name    : Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.W_formula
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:14:37.506823+00:00
-- url     : https://prove2.me/theorems/f1344c5c-2470-508a-ae64-a88d44375e19
-- title:
--   Unramified Whittaker GL2: W formula
-- statement:
--   The Unramified Whittaker GL2 construction uses the W formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L49-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/IndicatorIntegersEq.lean#L49-L118

import Definitions.hex_8a.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacteristicFunctionIntegralInvariant
import Definitions.hex_2e.hex_d7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_IndicatorIntegersEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel NNReal
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.UnramifiedWhittakerGL2.W_formula (ψ : AddChar F Circle) (hψ : IsStd ψ) (μ₁ μ₂ : Fˣ →* ℂˣ)
    (hr₁ : IsUnramifiedChar μ₁) (hr₂ : IsUnramifiedChar μ₂) {u k : GL (Fin 2) F}
    (hu : u ∈ Iwasawa.unipotent F 2) (hk : k ∈ GLnLocal.integralGL F 2) (l : Fin 2 → ℤ) :
    W2 ψ μ₁ μ₂ (phi0 F) (u * Iwasawa.torusPow F 2 l * k) =
      ((μ₂ (unifUnit F) : ℂˣ) : ℂ) ^ (l 0 + l 1) *
        ((((residueCard F : ℝ≥0) ^ (-(l 0 + l 1)) : ℝ≥0) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
        ((ψ ((u : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ) * (residueCard F : ℂ) ^ (l 1) *
          ∑ j ∈ Finset.Icc (-l 0) (-l 1),
            ((((μ₁ (unifUnit F))⁻¹ * μ₂ (unifUnit F) : ℂˣ) : ℂ)) ^ j) := by sorry
