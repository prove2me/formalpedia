-- Prove2me | Theorems.hex_e2.hex_9e.Thm_GlobalTheory_FlagEmb_LChart_ne_zero_of_chart
-- name    : GlobalTheory.FlagEmb.LChart.ne_zero_of_chart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:41:15.406123+00:00
-- url     : https://prove2.me/theorems/e29ee6f1-2289-554e-9396-ce83831953c3
-- title:
--   LChart: ne zero of chart
-- statement:
--   The LChart construction uses the ne zero of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartSection.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartSection.lean#L44-L49

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
import Definitions.hex_1b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartCompatibleStatement
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerVectorBlockTriangularFrameChange
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_e9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartSection
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.LChart

theorem GlobalTheory.FlagEmb.LChart.ne_zero_of_chart {R k : Type} [CommRing R] [Field k] {N : ℕ} (c : R →+* k) (v : Fin (N + 1) → k)
    (hv : Ideal.span (Set.range v) = ⊤) (i : Fin (N + 1)) (h : ⊤ ≤ pt c v hv ⁻¹ᵁ chart R N i) : v i ≠ 0 := by sorry
