-- Prove2me | Theorems.hex_ef.hex_f2.Thm_GlobalTheory_ShFam_Hor_LogCh_latBasis_logCover_real_holo
-- name    : GlobalTheory.ShFam.Hor.LogCh.latBasis_logCover_real_holo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:57.174962+00:00
-- url     : https://prove2.me/theorems/eff20e7c-f42d-5595-a847-4d7078e79a36
-- title:
--   Log Ch: lat Basis log Cover real holo
-- statement:
--   The Log Ch construction uses the lat Basis log Cover real holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PunctPolydiscCoverLatticeBasisRealHolomorphic.lean#L24-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PunctPolydiscCoverLatticeBasisRealHolomorphic.lean#L24-L68

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_bc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPoint
import Definitions.hex_dd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExponentialOfSemiAbelianFibreLinearChange
import Definitions.hex_a2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMatAddMul
import Definitions.hex_96.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBasisRealBasisOfHolomorphicFamily
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalytic
import Definitions.hex_ee.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackAnalytic
import Definitions.hex_24.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscCoverLatticeBasisRealHolomorphic
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology
open GlobalTheory.ShFam.Hor GlobalTheory.CxPts
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.ShFam.Hor.LogCh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh

theorem GlobalTheory.ShFam.Hor.LogCh.latBasis_logCover_real_holo : ∀ (n a g r : ℕ) (K : (Fin n → ℂ) → Set (Fin g → ℂ)) (lam : (Fin n → ℂ) → Fin r → Fin g → ℂ), IsLatFam (Metric.ball 0 1) K → ContinuousOn lam (logDom n a) → (∀ s ∈ logDom n a, LinearIndependent ℤ (lam s) ∧ Submodule.span ℝ (Set.range (lam s)) = ⊤ ∧ ∀ w, w ∈ K (logExp a s) ↔ ∃ m : Fin r → ℤ, w = ∑ j, m j • lam s j) → r = 2 * g ∧ (∀ s ∈ logDom n a, LinearIndependent ℝ (lam s)) ∧ ∀ (j : Fin r) (k : Fin g), DifferentiableOn ℂ (fun s => lam s j k) (logDom n a) := by sorry
