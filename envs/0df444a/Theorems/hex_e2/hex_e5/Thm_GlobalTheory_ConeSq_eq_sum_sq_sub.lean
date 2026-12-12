-- Prove2me | Theorems.hex_e2.hex_e5.Thm_GlobalTheory_ConeSq_eq_sum_sq_sub
-- name    : GlobalTheory.ConeSq.eq_sum_sq_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:44:08.122372+00:00
-- url     : https://prove2.me/theorems/e2e526df-9eac-597b-8e04-7eb8c6d3b65e
-- title:
--   Cone Sq: eq sum sq sub
-- statement:
--   The Cone Sq construction uses the eq sum sq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFinsetSquaresConeOfCompactPosDef.lean#L72-L79

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_55.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefQuadMargin
import Definitions.hex_dc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetSquaresConeOfCompactPosDef
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.ConeSq
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.ConeSq.eq_sum_sq_sub (M : Matrix ι ι ℝ) (hM : ∀ a b, M a b = M b a) :
    M = ∑ p : ι × ι, (M p.1 p.2 / 4) • (sq (plus p.1 p.2) - sq (minus p.1 p.2)) := by sorry
