-- Prove2me | Theorems.hex_dd.hex_8a.Thm_GlobalTheory_HTLat_Model_pairV_eq_zero
-- name    : GlobalTheory.HTLat.Model.pairV_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:10:54.137061+00:00
-- url     : https://prove2.me/theorems/dd8a4f7f-be65-56ff-b2f4-6fef9e58c279
-- title:
--   Model: pair V eq zero
-- statement:
--   The Model construction uses the pair V eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPointGaussian.lean#L71-L76

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.Model
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
  [Algebra ℤ_[p] C] [IsAlgClosed C] [CharZero C]

theorem GlobalTheory.HTLat.Model.pairV_eq_zero {τ τ' : Λ →+* O} {x y : P.V} (hx : x ∈ P.eigV τ) (hy : y ∈ P.eigV τ') (a : Λ)
    (ha : algebraMap O C (τ a) ≠ algebraMap O C (τ' (star a))) : P.pairV x y = 0 := by sorry
