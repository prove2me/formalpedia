-- Prove2me | Theorems.hex_e1.hex_8c.Thm_GlobalTheory_FlatModel_norm_minor_sub_le
-- name    : GlobalTheory.FlatModel.norm_minor_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:45:38.959381+00:00
-- url     : https://prove2.me/theorems/e18c7af4-d48e-5aed-a23e-81e575b9f5f2
-- title:
--   Flat Model: norm minor sub le
-- statement:
--   The Flat Model construction uses the norm minor sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPowerTangent.lean#L87-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModelLevelPPowerTangent.lean#L87-L134

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_6d.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicComparisonStatement
import Definitions.hex_88.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointFrameMapStatement
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointCompleteFieldStatement
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelPAdicOverInclusionStatement
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLevelPPowerTangent
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory.FlatModel
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.FlatModel

theorem GlobalTheory.FlatModel.norm_minor_sub_le {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)] (P : PtP E p)
    (n : ℕ) {V J : Type} [CommRing V] (β : V →+* 𝓞_ℂ_[p]) {N g m : ℕ} (T : J → Fin N → V)
    (h : Fin N → Fin g → 𝓞_ℂ_[p]) (ta : Fin N → P.T) (xb : Fin g → LieG P.Gt)
    (hh : ∀ a b, h a b - (P.al₀ (ta a)).1 (xb b) ∈ Ideal.span {(p : 𝓞_ℂ_[p]) ^ n})
    (I : Fin m → J) (U : Fin m → Fin g → 𝓞_ℂ_[p]) :
    ‖((pairDet (covec β T h I) U : 𝓞_ℂ_[p]) : ℂ_[p]) -
      (Matrix.of fun k k' => P.pairV (∑ b, (U k b : ℂ_[p]) • P.bLie (xb b))
        (∑ a, (β (T (I k') a) : ℂ_[p]) ⊗ₜ[ℤ_[p]] ta a)).det‖ ≤ (p : ℝ)⁻¹ ^ n := by sorry
