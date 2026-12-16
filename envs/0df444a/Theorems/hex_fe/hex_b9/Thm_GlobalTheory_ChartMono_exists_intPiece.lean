-- Prove2me | Theorems.hex_fe.hex_b9.Thm_GlobalTheory_ChartMono_exists_intPiece
-- name    : GlobalTheory.ChartMono.exists_intPiece
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:13.27548+00:00
-- url     : https://prove2.me/theorems/feb91ece-1190-5050-a892-59bdd7650015
-- title:
--   Chart Mono: exists int Piece
-- statement:
--   The Chart Mono construction uses the exists int Piece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpan.lean#L50-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeMultipleRationalSpan.lean#L50-L112

import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeMultipleRationalSpan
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
noncomputable section
open GlobalTheory GlobalTheory.ChartMono

theorem GlobalTheory.ChartMono.exists_intPiece : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (φ : InvFun (𝓞 E)) (X : Type)
    [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (k : ℕ)
    (δ : Fin k → LinearMap.BilinForm ℤ X) (N : ℕ) (S : Set (LinearMap.BilinForm ℤ X)), IsPolFanOn H.bar φ X →
    IsCone H.bar φ δ → (∀ β ∈ S, ∃ (M : ℕ) (a : Fin k → ℤ), 0 < M ∧ (M : ℤ) • β = ∑ i, a i • δ i) →
    ∀ be : LinearMap.BilinForm ℤ X, GlobalTheory.ChartMono.InRealCone δ be → ∃ ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ,
      (ℓ be : ℝ) = N * φ.evalZ be ∧ ∀ β ∈ S, β ∈ balForms H.bar X → (∀ y, 0 ≤ β y y) → N * φ.evalZ β ≤ ℓ β := by sorry
