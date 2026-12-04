-- Prove2me | Theorems.hex_e5.hex_14.Thm_GlobalTheory_RealLift_SteepHarm_pderiv_eq_zero_of_coeff
-- name    : GlobalTheory.RealLift.SteepHarm.pderiv_eq_zero_of_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:37:01.330212+00:00
-- url     : https://prove2.me/theorems/e5145149-7cd8-5a5b-9659-4efb3470bb45
-- title:
--   Steep Harm: pderiv eq zero of coeff
-- statement:
--   The Steep Harm construction uses the pderiv eq zero of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L265-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L265-L271

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_00.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicHomogeneousOfKType
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_2c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLtAddRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SteepHarm

theorem GlobalTheory.RealLift.SteepHarm.pderiv_eq_zero_of_coeff {σ : Type} [DecidableEq σ] (f : MvPolynomial σ ℂ) (v : σ)
    (h : ∀ α, coeff α f ≠ 0 → α v = 0) : pderiv v f = 0 := by sorry
