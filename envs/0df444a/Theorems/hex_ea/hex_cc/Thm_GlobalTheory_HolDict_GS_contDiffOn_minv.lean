-- Prove2me | Theorems.hex_ea.hex_cc.Thm_GlobalTheory_HolDict_GS_contDiffOn_minv
-- name    : GlobalTheory.HolDict.GS.contDiffOn_minv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:30:40.818656+00:00
-- url     : https://prove2.me/theorems/eacc6c95-e0b0-5e9f-a127-45401f879a3e
-- title:
--   GS: cont Diff On minv
-- statement:
--   The GS construction uses the cont Diff On minv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGramSchmidtIndefiniteHermitianFrames.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothGramSchmidtIndefiniteHermitianFrames.lean#L22-L30

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_94.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfA
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HolDict ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up.LUPf
open scoped ContDiff
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.GS
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

theorem GlobalTheory.HolDict.GS.contDiffOn_minv {m : Type} [Fintype m] [DecidableEq m] (f : E → Matrix m m ℂ)
    (hf : ∀ i j, ContDiffOn ℝ ∞ (fun x => f x i j) s) (hd : ∀ x ∈ s, (f x).det ≠ 0) (i j : m) :
    ContDiffOn ℝ ∞ (fun x => (f x)⁻¹ i j) s := by sorry
