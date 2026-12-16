-- Prove2me | Theorems.hex_fe.hex_52.Thm_GlobalTheory_PolFan_StarDen_lin_cons
-- name    : GlobalTheory.PolFan.StarDen.lin_cons
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:30.238393+00:00
-- url     : https://prove2.me/theorems/fe528e13-1976-5481-9df5-b435c8c9ce6e
-- title:
--   Star Den: lin cons
-- statement:
--   The Star Den construction uses the lin cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthCommonDenominatorRankLe.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthCommonDenominatorRankLe.lean#L47-L58

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarDen
variable {X : Type} [AddCommGroup X] {m m' : ℕ}

theorem GlobalTheory.PolFan.StarDen.lin_cons (u : LinearMap.BilinForm ℤ X) (γ : Fin m → LinearMap.BilinForm ℤ X)
    (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (β : LinearMap.BilinForm ℤ X) (a : ℝ) (c : Fin m → ℝ)
    (h : toReal β = a • toReal u + ∑ i, c i • toReal (γ i)) : (ℓ β : ℝ) = a * ℓ u + ∑ i, c i * ℓ (γ i) := by sorry
