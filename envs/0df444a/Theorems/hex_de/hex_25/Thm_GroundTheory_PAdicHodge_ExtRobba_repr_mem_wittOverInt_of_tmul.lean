-- Prove2me | Theorems.hex_de.hex_25.Thm_GroundTheory_PAdicHodge_ExtRobba_repr_mem_wittOverInt_of_tmul
-- name    : GroundTheory.PAdicHodge.ExtRobba.repr_mem_wittOverInt_of_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:30:52.75305+00:00
-- url     : https://prove2.me/theorems/de25e67f-ab7d-5c90-a5e2-020d890aa46d
-- title:
--   Ext Robba: repr mem witt Over Int of tmul
-- statement:
--   The Ext Robba construction uses the repr mem witt Over Int of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L217-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaGamma.lean#L217-L221

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ

theorem GroundTheory.PAdicHodge.ExtRobba.repr_mem_wittOverInt_of_tmul (hι : ∀ a, ‖ι a‖ ≤ 1) {w : WittOver p ι}
    (hw : w ∈ wittOverInt p ι) (o : normInteger K) (j : Fin (ramIdx p hϖ)) :
    (gammaBasis p ι hϖ).repr (w ⊗ₜ o) j ∈ wittOverInt p ι := by sorry
