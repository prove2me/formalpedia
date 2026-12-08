-- Prove2me | Theorems.hex_f2.hex_3f.Thm_GlobalTheory_HessForm_hess_symm
-- name    : GlobalTheory.HessForm.hess_symm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:03:50.762137+00:00
-- url     : https://prove2.me/theorems/f23f45da-ffa5-5b54-898c-23e5d648bbf9
-- title:
--   Hess Form: hess symm
-- statement:
--   The Hess Form construction uses the hess symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L105-L107

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HessForm.hess_symm {F : Fl ι p q → ℝ} {x : Fl ι p q} (hF : ContDiffAt ℝ 2 F x) (u v : Fl ι p q) :
    hess F x u v = hess F x v u := by sorry
