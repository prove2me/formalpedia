-- Prove2me | Theorems.hex_fa.hex_3f.Thm_GlobalTheory_AdmLoc_SameFactors_prod_comm
-- name    : GlobalTheory.AdmLoc.SameFactors.prod_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:58:33.822316+00:00
-- url     : https://prove2.me/theorems/fa3f1af4-294d-4ef2-b16e-465241efa0bc
-- title:
--   Same Factors: prod comm
-- statement:
--   The Same Factors construction uses the prod comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSeriesOfExact.lean#L139-L141

import Mathlib
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc
variable {R : Type} [Ring R]
variable {M M' A A' C C' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup C] [Module R C] [AddCommGroup C'] [Module R C']

theorem GlobalTheory.AdmLoc.SameFactors.prod_comm (hA : IsFiniteLength R A) (hC : IsFiniteLength R C) :
    SameFactors R (A × C) (C × A) := by sorry
