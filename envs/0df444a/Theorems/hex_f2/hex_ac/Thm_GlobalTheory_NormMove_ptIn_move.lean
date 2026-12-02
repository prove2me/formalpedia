-- Prove2me | Theorems.hex_f2.hex_ac.Thm_GlobalTheory_NormMove_ptIn_move
-- name    : GlobalTheory.NormMove.ptIn_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:56.493497+00:00
-- url     : https://prove2.me/theorems/f2acdd92-26c6-5a31-a5b4-0e281acc64b7
-- title:
--   Norm Move: pt In move
-- statement:
--   The Norm Move construction uses the pt In move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFormFamilyHypothesesChangedSecondNorm.lean#L197-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFormFamilyHypothesesChangedSecondNorm.lean#L197-L202

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNorm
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
open GlobalTheory GlobalTheory.NormMove
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (n : SecNorm B) {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (S : Scal B)
set_option maxHeartbeats 4000000

theorem GlobalTheory.NormMove.ptIn_move (Tn : ℕ) (c Gc PH Prw Pet : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (h : PtIn S Tn G c Gc PH Prw Pet nus) : PtIn (sT n S) Tn (gT n G) c Gc PH Prw Pet nus := by sorry
