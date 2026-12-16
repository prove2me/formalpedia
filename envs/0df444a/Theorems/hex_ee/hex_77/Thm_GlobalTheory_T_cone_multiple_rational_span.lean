-- Prove2me | Theorems.hex_ee.hex_77.Thm_GlobalTheory_T_cone_multiple_rational_span
-- name    : GlobalTheory.T.cone_multiple_rational_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:44:41.212536+00:00
-- url     : https://prove2.me/theorems/ee77b62b-123d-5908-9305-465515cec53e
-- title:
--   T: cone multiple rational span
-- statement:
--   The T construction uses the cone multiple rational span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpanStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpanStatement.lean#L8-L9

import Mathlib
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpan
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_0f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cone_multiple_rational_span : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (k : ℕ) (δ : Fin k → LinearMap.BilinForm ℤ X) (N : ℕ) (S : Set (LinearMap.BilinForm ℤ X)), IsPolFanOn H.bar φ X → IsCone H.bar φ δ → (∀ β ∈ S, ∃ (M : ℕ) (a : Fin k → ℤ), 0 < M ∧ (M : ℤ) • β = ∑ i, a i • δ i) → ∀ be : LinearMap.BilinForm ℤ X, GlobalTheory.ChartMono.InRealCone δ be → ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ, (ℓ be : ℝ) = N * φ.evalZ be ∧ ∀ β ∈ S, β ∈ balForms H.bar X → (∀ y, 0 ≤ β y y) → N * φ.evalZ β ≤ ℓ β := by sorry
