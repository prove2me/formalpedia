-- Prove2me | Theorems.hex_ed.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Plug_SlopeVol_clear_integral
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol.clear_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:16:19.603905+00:00
-- url     : https://prove2.me/theorems/edee2398-ccf1-5c9b-b204-b8a667c98583
-- title:
--   Slope Vol: clear integral
-- statement:
--   The Slope Vol construction uses the clear integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformAllNormHeightBound.lean#L171-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UniformAllNormHeightBound.lean#L171-L221

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_e9.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerOriginComponentBoundStatement
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormDegreeBoundStatement
import Definitions.hex_3d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFrameComponentBoundStatement
import Definitions.hex_0e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullIntersectionWeightBoundStatement
import Definitions.hex_52.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformNormAllTowerBoundStatement
import Definitions.hex_b9.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LowHeightOfGivenStatement
import Definitions.hex_24.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelSmallSectionsMulStatement
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CountVolumePowerComparisonStatement
import Definitions.hex_a9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TowerWeightOfZeroStatement
import Definitions.hex_31.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UniformAllNormHeightBound
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Plug.SlopeVol.clear_integral {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (hHT : HTLow Xo c) {Bd : ℝ} {S : Finset ℕ}
    (hS : GlobalTheory.CompHt.htPrimes l Bd = ↑S) (Z : Comp Xo c) (u : GlobalTheory.AllWt.Weight Dw) (f : Rul Xo c)
    (hf : f ∈ GlobalTheory.AllWt.cuspOn U Z (GlobalTheory.AllWt.wtOf Dw u 0))
    (hv : ∀ (p : ℕ) (la : HeightOneSpectrum (𝓞 c.F)), p.Prime → ((p : ℕ) : 𝓞 c.F) ∈ la.asIdeal →
      ∀ v ∈ (GlobalTheory.CompHt.recVals Xo c).1 la,
        ((-((vLa la (p : c.F) : ℝ) * (if p ∈ S then exTwo E p else 0) * GlobalTheory.CovHt.l1 u) : ℝ) : EReal) ≤ v f) :
    ∀ la, ∀ w ∈ (GlobalTheory.CompHt.mixVals Xo c Bd).1 la, 0 ≤ w (((clearN E S u : ℕ) : c.F) • f) := by sorry
