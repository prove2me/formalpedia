-- Prove2me | Theorems.hex_dd.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_exists_fibreCurve
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_fibreCurve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:58:30.381811+00:00
-- url     : https://prove2.me/theorems/dd2ede4b-b07f-450d-b1b1-5ef6f80ed2cb
-- title:
--   Fib Line: exists fibre Curve
-- statement:
--   The Fib Line construction uses the exists fibre Curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L350-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L350-L359

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_fibreCurve : ∃ (X : Scheme.{0}) (Ω : Type) (_ : Field Ω) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ϖ : Ω)
    (Γ : FibreCurve ξ ϖ), IsCptGen ξ ∧ ϖ ≠ 0 ∧ ¬ IsClosed ({centre Γ.η} : Set X) := by sorry
