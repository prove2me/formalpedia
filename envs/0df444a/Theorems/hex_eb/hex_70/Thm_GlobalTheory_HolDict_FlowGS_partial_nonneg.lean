-- Prove2me | Theorems.hex_eb.hex_70.Thm_GlobalTheory_HolDict_FlowGS_partial_nonneg
-- name    : GlobalTheory.HolDict.FlowGS.partial_nonneg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:25:58.269416+00:00
-- url     : https://prove2.me/theorems/eb70ebcc-e15a-50cb-8bdd-43677f7389ef
-- title:
--   Flow GS: partial nonneg
-- statement:
--   The Flow GS construction uses the partial nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialNonneg.lean#L91-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialNonneg.lean#L91-L117

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_5a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialNonneg
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.FlowGS

theorem GlobalTheory.HolDict.FlowGS.partial_nonneg (q n : ℕ) (g : ℕ → ℝ) (hg : ∀ a, 0 ≤ g a) (hz : ∀ a, n ≤ a → g a = 0)
    (hn : ∑ a ∈ Finset.range n, ReciprocityTheory.ChartRestriction.G.FD.sgn q a * g a = 0) (k : ℕ) :
    0 ≤ ∑ a ∈ Finset.range k, ReciprocityTheory.ChartRestriction.G.FD.sgn q a * g a := by sorry
