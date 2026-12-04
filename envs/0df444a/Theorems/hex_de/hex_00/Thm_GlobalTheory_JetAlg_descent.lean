-- Prove2me | Theorems.hex_de.hex_00.Thm_GlobalTheory_JetAlg_descent
-- name    : GlobalTheory.JetAlg.descent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:09:46.972591+00:00
-- url     : https://prove2.me/theorems/de00a460-ba7c-5b1f-94f4-a9c3251eb2a8
-- title:
--   Jet Alg: descent
-- statement:
--   The Jet Alg construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L92-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L92-L116

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetAlg.descent {σ κ : Type} [Fintype κ] (v : κ → MvPolynomial σ ℂ) (hv : LinearIndependent ℂ v)
    (hvA : ∀ k, v k ∈ algPol σ) (x : κ → ℂ) (hQ : ∑ k, x k • v k ∈ algPol σ) (k : κ) :
    IsAlgebraic ℚ (x k) := by sorry
