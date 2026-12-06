-- Prove2me | Theorems.hex_e0.hex_87.Thm_ssc_tm_residue_add_sub
-- name    : ssc_tm_residue_add_sub
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:12.957184+00:00
-- url     : https://prove2.me/theorems/e0878c6f-052b-513a-8828-6a7ac31d14d1
-- title:
--   Correctness of fixed-width addition and subtraction
-- statement:
--   The little-endian sum or difference represents the corresponding operation modulo the width of the operands.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, computational ingredients of the contraction theorem and its Boolean specialization

import Definitions.hex_8b.hex_e6.Def_SscModularWords
import Mathlib.Data.ZMod.Basic

open Ssc Ssc.WordArithmetic

theorem ssc_tm_residue_add_sub (sub : Bool) (x y : List Bool) (len : x.length=y.length) :
    let R := ZMod (2^x.length)
    (bitsValue (addWord sub x y) : R) =
      if sub then (bitsValue x:R)-(bitsValue y:R) else (bitsValue x:R)+(bitsValue y:R) := by sorry
