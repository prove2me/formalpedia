-- Prove2me | Theorems.hex_dd.hex_f6.Thm_GlobalTheory_GradedNorm_grSq_diagonal
-- name    : GlobalTheory.GradedNorm.grSq_diagonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:40:52.152673+00:00
-- url     : https://prove2.me/theorems/ddf6594a-d5aa-5e5b-bc25-b585640edad4
-- title:
--   Graded Norm: gr Sq diagonal
-- statement:
--   The Graded Norm construction uses the gr Sq diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DualGramInterpGram.lean#L54-L59

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_66.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLocalHomOfAlgebraic
import Definitions.hex_da.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseChange
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.GradedNorm
open Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.LieMet
open scoped ComplexOrder
variable {m : ℕ}

theorem GlobalTheory.GradedNorm.grSq_diagonal {d : Fin m → ℝ} (hd : ∀ a, d a ≠ 0) (i : Fin m) : grSq (diagonal fun a => (d a : ℂ)) i = d i := by sorry
