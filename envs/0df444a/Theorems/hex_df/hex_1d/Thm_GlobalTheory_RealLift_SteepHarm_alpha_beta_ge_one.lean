-- Prove2me | Theorems.hex_df.hex_1d.Thm_GlobalTheory_RealLift_SteepHarm_alpha_beta_ge_one
-- name    : GlobalTheory.RealLift.SteepHarm.alpha_beta_ge_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:39:51.40874+00:00
-- url     : https://prove2.me/theorems/df1ddf50-4335-5c74-a68d-e183ab71f00b
-- title:
--   Steep Harm: alpha beta ge one
-- statement:
--   The Steep Harm construction uses the alpha beta ge one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L207-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLtAddRoot.lean#L207-L219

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

theorem GlobalTheory.RealLift.SteepHarm.alpha_beta_ge_one (P Q P' Q' R S : ℕ) (κ : ℤ) (hN : GlobalTheory.RealLift.Num P Q P' Q' R S κ) :
    1 ≤ (κ : ℚ) / 2 - cPair R S ∧ 1 ≤ (κ : ℚ) / 2 + cPair R S := by sorry
