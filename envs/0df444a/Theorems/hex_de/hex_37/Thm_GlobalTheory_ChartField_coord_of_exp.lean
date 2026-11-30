-- Prove2me | Theorems.hex_de.hex_37.Thm_GlobalTheory_ChartField_coord_of_exp
-- name    : GlobalTheory.ChartField.coord_of_exp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:16:46.700348+00:00
-- url     : https://prove2.me/theorems/de37cd5c-ef33-5ccc-b52e-aae564ad8d32
-- title:
--   Chart Field: coord of exp
-- statement:
--   The Chart Field construction uses the coord of exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/NabValNTransport.lean#L151-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/NabValNTransport.lean#L151-L182

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_b2.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_HarmonicValuesEqOfRelatedBiextensions
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_7f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonNCongr
import Definitions.hex_a7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NabValNTransport
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
open GlobalTheory.ChartCmp GlobalTheory.ChartVal GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.ChartField
variable {k : Type} [CommRing k] {d n : ℕ}

theorem GlobalTheory.ChartField.coord_of_exp (α β α' β' : Q k d 1) (h : IsInvPair α.1 β.1) (h' : IsInvPair α'.1 β'.1) :
    IsInvPair (ac α β').1 (ac α' β).1 ∧ ac (ac α β') α' = α ∧
    (∀ F F' L : Q k d 2, op F (ac α (gen 0 : Q k d 2)) (ac α (gen 1)) = ac α L →
      op F' (ac α' (gen 0 : Q k d 2)) (ac α' (gen 1)) = ac α' L → ∀ i, F'.1 i = transF F.1 (ac α β').1 (ac α' β).1 i) ∧
    ∀ A A' D : Q k d 1, ac A α = ac α D → ac A' α' = ac α' D →
      A'.1 = comp1 (ac α' β).1 (comp1 A.1 (ac α β').1) := by sorry
