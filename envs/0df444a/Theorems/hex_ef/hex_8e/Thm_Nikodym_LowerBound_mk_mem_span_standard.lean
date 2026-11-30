-- Prove2me | Theorems.hex_ef.hex_8e.Thm_Nikodym_LowerBound_mk_mem_span_standard
-- name    : Nikodym.LowerBound.mk_mem_span_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:16:55.837682+00:00
-- url     : https://prove2.me/theorems/ef8e3bae-4fe6-5dac-a469-b76e664c6de5
-- title:
--   Lower Bound: mk mem span standard
-- statement:
--   Blueprint H01: the class of a polynomial of total degree at most `t` lies in the span of the
--   classes of the standard monomials of degree at most `t`. Proof by well-founded induction on the
--   `degLex` degree, cancelling the leading term either against a standard monomial or against an
--   element of `I` with the same leading exponent.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L135-L194
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L135-L194

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.mk_mem_span_standard (I : Ideal (MvPolynomial (Fin d) K)) (t : ℕ)
    (f : MvPolynomial (Fin d) K) (hf : f.totalDegree ≤ t) :
    Ideal.Quotient.mk I f ∈ Submodule.span K
      ((fun α ↦ Ideal.Quotient.mk I (monomial α (1 : K))) ''
        {α ∈ standardExponents I | α.degree ≤ t}) := by sorry
