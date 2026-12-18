-- Prove2me | Theorems.hex_e6.hex_7f.Thm_GlobalTheory_ShFam_Pad_RelDim_smooth_chart
-- name    : GlobalTheory.ShFam.Pad.RelDim.smooth_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T22:51:37.010789+00:00
-- url     : https://prove2.me/theorems/e67fbdb5-cbbd-5cbb-9d20-e8d7778c3b0b
-- title:
--   Rel Dim: smooth chart
-- statement:
--   The Rel Dim construction uses the smooth chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimComponent.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopologicalKrullDimComponent.lean#L19-L26

import Mathlib
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_ed.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KawamataViehwegVanishingNumberFieldTwist
import Definitions.hex_73.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothXF
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystemStatement
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartSmoothRelativeDimensionStatement
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpenStatement
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDimEqShimuraDimStatement
import Definitions.hex_87.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimComponent
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.RelDim

theorem GlobalTheory.ShFam.Pad.RelDim.smooth_chart {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀)
    (hfull : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) (a : Fin Z.m) :
    SmoothOfRelativeDimension (Dw.dim + ∑ τ : E →+* ℂ, (Dw.mult τ).choose 2) (spMap (Z.alg a)) := by sorry
