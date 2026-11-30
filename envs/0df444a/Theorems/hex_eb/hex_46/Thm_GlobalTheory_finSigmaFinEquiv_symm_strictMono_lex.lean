-- Prove2me | Theorems.hex_eb.hex_46.Thm_GlobalTheory_finSigmaFinEquiv_symm_strictMono_lex
-- name    : GlobalTheory.finSigmaFinEquiv_symm_strictMono_lex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:49:53.090134+00:00
-- url     : https://prove2.me/theorems/eb462f27-cec0-5140-9019-b8dbf4f66812
-- title:
--   Global Theory: fin Sigma Fin Equiv symm strict Mono lex
-- statement:
--   The Global Theory construction uses the fin Sigma Fin Equiv symm strict Mono lex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinSigmaFinEquivSymmStrictMonoToLex.lean#L45-L57

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.finSigmaFinEquiv_symm_strictMono_lex :
    ∀ (s : ℕ) (t : Fin s → ℕ), StrictMono fun c : Fin (∑ a, t a) =>
      (toLex (finSigmaFinEquiv.symm c) : Σₗ a, Fin (t a)) := by sorry
