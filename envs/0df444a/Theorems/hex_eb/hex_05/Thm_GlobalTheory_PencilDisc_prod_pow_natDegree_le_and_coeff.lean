-- Prove2me | Theorems.hex_eb.hex_05.Thm_GlobalTheory_PencilDisc_prod_pow_natDegree_le_and_coeff
-- name    : GlobalTheory.PencilDisc.prod_pow_natDegree_le_and_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:56:43.068684+00:00
-- url     : https://prove2.me/theorems/eb05c9c2-1186-59f3-a57d-82bc5b8ea5c9
-- title:
--   Pencil Disc: prod pow nat Degree le and coeff
-- statement:
--   The Pencil Disc construction uses the prod pow nat Degree le and coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PencilLinePolynomialNatDegreeLeAndCoeff.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PencilLinePolynomialNatDegreeLeAndCoeff.lean#L13-L26

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_61.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedLatticeZeroCycleHeight
import Definitions.hex_18.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapLine
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PencilLinePolynomialNatDegreeLeAndCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.HSChoice GlobalTheory.PencilDisc
open GlobalTheory GlobalTheory.PencilDisc

theorem GlobalTheory.PencilDisc.prod_pow_natDegree_le_and_coeff {R ι : Type} [CommRing R] (s : Finset ι) (v : ι → Polynomial R) (w m : ι → ℕ)
    (h : ∀ p, (v p).natDegree ≤ w p) :
    (∏ p ∈ s, v p ^ m p).natDegree ≤ ∑ p ∈ s, m p * w p ∧
      (∏ p ∈ s, v p ^ m p).coeff (∑ p ∈ s, m p * w p) = ∏ p ∈ s, (v p).coeff (w p) ^ m p := by sorry
