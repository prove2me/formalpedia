-- Prove2me | Theorems.hex_ea.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_Centre_valuation_aeval_le
-- name    : GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre.valuation_aeval_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:47:57.389403+00:00
-- url     : https://prove2.me/theorems/ea799e9b-b0ad-59ea-bc58-eba4ef7e191d
-- title:
--   Centre: valuation aeval le
-- statement:
--   The Centre construction uses the valuation aeval le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlace.lean#L60-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlace.lean#L60-L64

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
include hc hle

theorem GlobalTheory.CompanionTheory.Ar.GeoDeg.Centre.valuation_aeval_le {g : MRing J} {e : B → ℕ} (hg : IsMultiHomog g e) :
    v.valuation (aeval w g) ≤ ∏ k, v.valuation (w ⟨k, c k⟩) ^ e k := by sorry
