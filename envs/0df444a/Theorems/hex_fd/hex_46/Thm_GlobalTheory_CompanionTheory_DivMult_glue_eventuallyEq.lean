-- Prove2me | Theorems.hex_fd.hex_46.Thm_GlobalTheory_CompanionTheory_DivMult_glue_eventuallyEq
-- name    : GlobalTheory.CompanionTheory.DivMult.glue_eventuallyEq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:24:56.531724+00:00
-- url     : https://prove2.me/theorems/fd462db0-e44b-51b3-9656-88d4f095df0b
-- title:
--   Div Mult: glue eventually Eq
-- statement:
--   The Div Mult construction uses the glue eventually Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DivisibilityStatement.lean#L58-L67

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_bc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DivisibilityStatement
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open Filter Set Metric GlobalTheory.Cont
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivMult
variable {h F A : ℂ → ℂ} {R : ℝ}

theorem GlobalTheory.CompanionTheory.DivMult.glue_eventuallyEq (hA : Differentiable ℂ A) (hne : ∃ z, A z ≠ 0) (he : ∀ z : ℂ, R < z.re → F z = A z * h z) (s : ℂ) :
    glue h F A R =ᶠ[𝓝[≠] s] fun z => F z / A z := by sorry
