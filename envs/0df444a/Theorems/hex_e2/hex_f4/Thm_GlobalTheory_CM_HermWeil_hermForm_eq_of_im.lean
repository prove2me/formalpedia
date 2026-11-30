-- Prove2me | Theorems.hex_e2.hex_f4.Thm_GlobalTheory_CM_HermWeil_hermForm_eq_of_im
-- name    : GlobalTheory.CM.HermWeil.hermForm_eq_of_im
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:24.887072+00:00
-- url     : https://prove2.me/theorems/e2f46147-4aa2-4210-8d4d-5d489a698983
-- title:
--   Herm Weil: herm Form eq of im
-- statement:
--   The Herm Weil construction uses the herm Form eq of im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/WeilEqIffHermFormEqComplex.lean#L65-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/WeilEqIffHermFormEqComplex.lean#L65-L98

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.HermWeil

theorem GlobalTheory.CM.HermWeil.hermForm_eq_of_im {p q a b : ℕ} (HA : Matrix (Fin a) (Fin a) ℂ) (HB : Matrix (Fin b) (Fin b) ℂ)
    (F₁ : (Fin p → ℂ) →ₗ[ℂ] (Fin a → ℂ)) (F₂ : (Fin q → ℂ) →ₗ[ℂ] (Fin a → ℂ))
    (G₁ : (Fin p → ℂ) →ₗ[ℂ] (Fin b → ℂ)) (G₂ : (Fin q → ℂ) →ₗ[ℂ] (Fin b → ℂ))
    {S : Set (Fin p → ℂ)} {T : Set (Fin q → ℂ)} (hS : Submodule.span ℝ S = ⊤) (hT : Submodule.span ℝ T = ⊤)
    (h : ∀ z ∈ S, ∀ w ∈ T, (hermForm HA (F₁ z) (F₂ w)).im = (hermForm HB (G₁ z) (G₂ w)).im) (z w) :
    hermForm HA (F₁ z) (F₂ w) = hermForm HB (G₁ z) (G₂ w) := by sorry
