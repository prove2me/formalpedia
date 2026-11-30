-- Prove2me | Theorems.hex_e5.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_eq_of_fock
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.eq_of_fock
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:36:44.187831+00:00
-- url     : https://prove2.me/theorems/e5d4e186-cfb8-5b0b-a3f9-a1397e4654b0
-- title:
--   Trace Integrality: eq of fock
-- statement:
--   The Trace Integrality construction uses the eq of fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/BranchingNormalisedOfAdjoint.lean#L141-L148

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.eq_of_fock {κ : Type} (V : Submodule ℂ (MvPolynomial κ ℂ)) (a b : MvPolynomial κ ℂ) (ha : a ∈ V) (hb : b ∈ V)
    (h : ∀ v ∈ V, fockF a v = fockF b v) : a = b := by sorry
