-- Prove2me | Theorems.hex_de.hex_61.Thm_GlobalTheory_GaussLocal_equivOfIsLocalization_algebraMap
-- name    : GlobalTheory.GaussLocal.equivOfIsLocalization_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:56:59.764669+00:00
-- url     : https://prove2.me/theorems/de6124b2-5980-4ace-b00b-fa70e120bb7f
-- title:
--   Gauss Local: equiv Of Is Localization algebra Map
-- statement:
--   The Gauss Local construction uses the equiv Of Is Localization algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/AlgebraMapBaseMemMaximalIdealIff.lean#L330-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/QuasicoherentCohomology/AlgebraMapBaseMemMaximalIdealIff.lean#L330-L334

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_AlgebraMapBaseMemMaximalIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial IsLocalRing
noncomputable section
open GlobalTheory
open GlobalTheory.GaussLocal
variable {O : Type*} [CommRing O] (p : Ideal O) [p.IsPrime] (σ : Type*)
variable {p σ}
variable (p σ)
variable {p} {O₂ : Type*} [CommRing O₂] {q : Ideal O₂} [q.IsPrime]
variable (p) (A : Type*) [CommRing A] [Algebra O A] [IsLocalRing A] [IsLocalization.AtPrime A p]

theorem GlobalTheory.GaussLocal.equivOfIsLocalization_algebraMap (f : MvPolynomial σ O) :
    equivOfIsLocalization p σ A (algebraMap _ _ f) =
      algebraMap _ _ (MvPolynomial.map (algebraMap O A) f) := by sorry
