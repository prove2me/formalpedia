-- Prove2me | Theorems.hex_ec.hex_c1.Thm_GlobalTheory_HerbCore_mulR_injOn
-- name    : GlobalTheory.HerbCore.mulR_injOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:37:24.74814+00:00
-- url     : https://prove2.me/theorems/ecc13658-acb7-5639-8dab-7f082eff645e
-- title:
--   Herb Core: mul R inj On
-- statement:
--   The Herb Core construction uses the mul R inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelLengthFiltrationInterKerCofactorLinearFactor.lean#L158-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelLengthFiltrationInterKerCofactorLinearFactor.lean#L158-L165

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}

theorem GlobalTheory.HerbCore.mulR_injOn (ha : Function.Injective a) (τ : S) {x : Fin N → RS a} (hx : x ∈ filKer a Fil τ)
    (h0 : mulR a N (lin a τ) x = 0) : x = 0 := by sorry
