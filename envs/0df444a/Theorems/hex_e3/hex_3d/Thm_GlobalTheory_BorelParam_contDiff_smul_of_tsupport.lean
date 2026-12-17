-- Prove2me | Theorems.hex_e3.hex_3d.Thm_GlobalTheory_BorelParam_contDiff_smul_of_tsupport
-- name    : GlobalTheory.BorelParam.contDiff_smul_of_tsupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:01:58.88594+00:00
-- url     : https://prove2.me/theorems/e33de924-1f57-5c75-8655-7f41826a3959
-- title:
--   Borel Param: cont Diff smul of tsupport
-- statement:
--   The Borel Param construction uses the cont Diff smul of tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L28-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L28-L39

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem GlobalTheory.BorelParam.contDiff_smul_of_tsupport (W : Set E) (φ : E → ℝ) (g : E → G) (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) (hφ : ContDiff ℝ ∞ φ) (hφW : tsupport φ ⊆ W) :
    ContDiff ℝ ∞ (fun x => φ x • g x) := by sorry
