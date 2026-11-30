-- Prove2me | Theorems.hex_e2.hex_f4.Thm_Formalism_L2_Indef_Tree_DepthTie_one_le_ramOver_below
-- name    : Formalism.L2.Indef.Tree.DepthTie.one_le_ramOver_below
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:48:54.541718+00:00
-- url     : https://prove2.me/theorems/e2f45597-271b-4f64-932f-5adc9a1f2ef9
-- title:
--   Depth Tie: one le ram Over below
-- statement:
--   The Depth Tie construction uses the one le ram Over below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthTie.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/DepthTie.lean#L71-L81

import Definitions.hex_d4.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCond
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_4e.hex_f0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_VwEqZeroOfNotMem
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_f1.hex_70.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthCondPf
import Definitions.hex_f0.hex_73.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_DepthTie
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
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.DepthTie
open NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.DIV Formalism.BasicNotions Formalism.L2.Indef.Tree.DepthCond
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {F : Type} [Field F] [NumberField F] [Algebra (𝓞 F) (𝓞 K)] [Algebra.IsIntegral (𝓞 F) (𝓞 K)]

theorem Formalism.L2.Indef.Tree.DepthTie.one_le_ramOver_below (v : HeightOneSpectrum (𝓞 K)) :
    1 ≤ Formalism.L2.Pj.ramOver (K := F) v ∧ 1 ≤ Formalism.L2.Pj.ramOverZ (Formalism.L2.Pj.placeBelow (K := F) v) := by sorry
