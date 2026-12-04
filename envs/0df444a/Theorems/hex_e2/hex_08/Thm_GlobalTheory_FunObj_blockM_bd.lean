-- Prove2me | Theorems.hex_e2.hex_08.Thm_GlobalTheory_FunObj_blockM_bd
-- name    : GlobalTheory.FunObj.blockM_bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T13:58:15.698901+00:00
-- url     : https://prove2.me/theorems/e20896d6-3bbb-5955-95f2-7e7fe5f5db2d
-- title:
--   Fun Obj: block M bd
-- statement:
--   The Fun Obj construction uses the block M bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L186-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightBelow.lean#L186-L191

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ

theorem GlobalTheory.FunObj.blockM_bd {l : ℕ} {x : ℚ} (h : x ∈ (Γ).blockM l) :
    -((Γ).e l : ℚ) - ((D.R.t : ℚ) - 1) / 2 ≤ x ∧ x ≤ -((Γ).e l : ℚ) + ((D.R.t : ℚ) - 1) / 2 := by sorry
