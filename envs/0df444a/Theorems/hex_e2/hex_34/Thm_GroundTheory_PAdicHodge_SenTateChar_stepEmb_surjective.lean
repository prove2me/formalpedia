-- Prove2me | Theorems.hex_e2.hex_34.Thm_GroundTheory_PAdicHodge_SenTateChar_stepEmb_surjective
-- name    : GroundTheory.PAdicHodge.SenTateChar.stepEmb_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:21:39.393125+00:00
-- url     : https://prove2.me/theorems/e234a901-575b-51dc-a244-a1472b1b9ca4
-- title:
--   Sen Tate Char: step Emb surjective
-- statement:
--   The Sen Tate Char construction uses the step Emb surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L111-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharStep.lean#L111-L137

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
variable {M M'} {hMM'}
omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional K M']
include hτp hgen

theorem GroundTheory.PAdicHodge.SenTateChar.stepEmb_surjective (φ : IntermediateField.extendScalars hMM' →ₐ[M] PadicAlgCl p) :
    ∃ j < p, stepEmb hMM' hτM j = φ := by sorry
