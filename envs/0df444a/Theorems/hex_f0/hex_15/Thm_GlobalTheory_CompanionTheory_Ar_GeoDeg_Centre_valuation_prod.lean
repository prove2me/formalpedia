-- Prove2me | Theorems.hex_f0.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_valuation_prod
-- name    : GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre.valuation_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T12:58:35.342601+00:00
-- url     : https://prove2.me/theorems/f015b53d-d59e-5285-a27d-f63753f34002
-- title:
--   Centre: valuation prod
-- statement:
--   The Centre construction uses the valuation prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlace.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlace.lean#L48-L51

import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_4a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
variable (v : Place (ZMod p) K) (w : (Σ k, J k) → K) (c : ∀ k, J k)
variable {v w c}
variable (hc : ∀ k, w ⟨k, c k⟩ ≠ 0) (hle : ∀ k i, v.valuation (w ⟨k, i⟩) ≤ v.valuation (w ⟨k, c k⟩))

theorem GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre.valuation_prod (e : B → ℕ) :
    v.valuation (∏ k, w ⟨k, c k⟩ ^ e k) = ∏ k, v.valuation (w ⟨k, c k⟩) ^ e k := by sorry
