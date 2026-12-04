-- Prove2me | Theorems.hex_e3.hex_b4.Thm_GlobalTheory_HoweR_hw_le_span_sup_coinv
-- name    : GlobalTheory.HoweR.hw_le_span_sup_coinv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:23:09.536261+00:00
-- url     : https://prove2.me/theorems/e3b4a9a6-1560-5130-80b5-755d5235664d
-- title:
--   Howe R: hw le span sup coinv
-- statement:
--   The Howe R construction uses the hw le span sup coinv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L54-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightLeSpanSupFockCoinvariants.lean#L54-L120

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
import Definitions.hex_c2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFockJointHarmonicsHighestWeightOfShape
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointShapeUniqueAndDegWEq
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvector
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Definitions.hex_78.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR MvPolynomial GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HoweR
open GlobalTheory.HoweR.MultOne

theorem GlobalTheory.HoweR.hw_le_span_sup_coinv : ∀ (P Q R S : ℕ) (x : ℚ) (μ' : Ix R S → ℚ), JointShape P Q R S (fun _ => x) μ' →
    ∃ f₀ : Formalism.BasicNotions.TH.Pol P Q R S, hwSub (fockAct2 P Q R S) μ' ≤ Submodule.span ℂ {f₀} ⊔ coinv P Q R S (x : ℂ) := by sorry
