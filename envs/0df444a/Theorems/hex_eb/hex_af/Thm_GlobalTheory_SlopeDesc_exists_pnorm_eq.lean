-- Prove2me | Theorems.hex_eb.hex_af.Thm_GlobalTheory_SlopeDesc_exists_pnorm_eq
-- name    : GlobalTheory.SlopeDesc.exists_pnorm_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:12:08.495588+00:00
-- url     : https://prove2.me/theorems/ebafc8f8-d449-5c51-8ebc-9c2521cd9379
-- title:
--   Slope Desc: exists pnorm eq
-- statement:
--   The Slope Desc construction uses the exists pnorm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPnormEq.lean#L21-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPnormEq.lean#L21-L83

import Mathlib
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_La1sqEqOfUnXEq
import Definitions.hex_41.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSecReadingDecreasingIntegerExponents
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT GlobalTheory.OrthoMetric GlobalTheory.SupFull GlobalTheory.CuspUnif GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}

theorem GlobalTheory.SlopeDesc.exists_pnorm_eq {U U' : Unf Xo c σ r} (hσ : GoodEmb c σ) (hU : IsUnf U) (hU' : IsUnf U')
    (hpq : 1 ≤ Dw.p + Dw.q) {xr : ℝ} (hξ : ∀ k (τ : E →+* ℂ), ‖τ (U.X k).ξ0‖ = xr)
    (hξ' : ∀ k (τ : E →+* ℂ), ‖τ (U'.X k).ξ0‖ = xr) {e : Ix Dw → ℤ} {f : Rul Xo c} (hf : f ∈ GlobalTheory.AllWt.secZ Xo c e)
    (la : ∀ k, FD.Wt (U.X k).Ψ r) (k' : U'.Comp) {la' : FD.Wt (U'.X k').Ψ r}
    (hs' : (U'.X k').IsSec la' (rdU U' f k')) : ∀ x₁ ∈ (U'.X k').dom, ∃ (k : U.Comp) (x : (U.X k).dom),
      (U.X k).firstMinimumSq x.1 = (U'.X k').firstMinimumSq x₁ ∧
      (U'.X k').pnorm la' (rdU U' f k') x₁ = (U.X k).pnorm (la k) (rdU U f k) x.1 := by sorry
