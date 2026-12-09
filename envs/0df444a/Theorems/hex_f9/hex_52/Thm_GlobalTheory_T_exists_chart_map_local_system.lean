-- Prove2me | Theorems.hex_f9.hex_52.Thm_GlobalTheory_T_exists_chart_map_local_system
-- name    : GlobalTheory.T.exists_chart_map_local_system
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T00:38:32.790375+00:00
-- url     : https://prove2.me/theorems/f9524c5d-3685-5a12-b214-4f931094d3ef
-- title:
--   T: exists chart map local system
-- statement:
--   The T construction uses the exists chart map local system property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartMapLocalSystemStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartMapLocalSystemStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ad.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystem
import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystemStatement
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_chart_map_local_system : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}, p.Prime → (p : ℂ) ∈ W.nonunits → ∀ (Z : Mdl Y i₀) (a : Fin Z.m), ∃ g : Sp Γ(Z.X, (Z.U a).1) ⟶ (Xo Z.i.l).XF Z.i.c, g ≫ (Y Z.i).j = Z.chart a ≫ Z.π ∧ g ≫ pullback.snd _ _ = spMap (Z.alg a) := by sorry
