-- Prove2me | Theorems.hex_e2.hex_77.Thm_Aux_w54_arith_ctrlAddConstInPlaceFn_ctrlSubConstInPlaceFn
-- name    : Aux_w54_arith.ctrlAddConstInPlaceFn_ctrlSubConstInPlaceFn
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T19:43:11.677624+00:00
-- url     : https://prove2.me/theorems/e2778ba7-3296-57b6-9551-ef34f384c3f3
-- title:
--   Controlled constant addition and subtraction are inverse
-- statement:
--   For natural w,c, let A_c add c modulo 2^w to a w-bit register when its control is one, and let S_c subtract c under the same control, preserving that control. For every (w+1)-bit string x, $$A_c(S_c(x))=x,\qquad S_c(A_c(x))=x.$$
-- source:
--   Reused accepted arithmetic proof by Robin Kothari, Prove2Me submission 0ac99132-8635-4775-91de-dd0ad0e55353 (Apache-2.0). Exact local formalization: Solutions/Section5LcgArithmeticFoundation.lean, lines 2626–2628; attribution is recorded in the file header. This copied foundation supports Section 5 of Krivcenko, Nguyen and de Wolf, https://arxiv.org/html/2609.40331v3; it is not a new contribution.

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_8f.hex_45.Def_Section5Verified_Section5LcgArithmeticFoundation
import Mathlib
set_option autoImplicit false
namespace Aux_w54_arith
end Aux_w54_arith
open Aux_w54_arith
open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement
open QuantumLTF.Membership.Supplement.LcgSym54 Thm49Primitives Thm410Router

theorem Aux_w54_arith.ctrlAddConstInPlaceFn_ctrlSubConstInPlaceFn (w c : ℕ) (x : Qubits (1 + w)) :
    Aux_w54_arith.ctrlAddConstInPlaceFn w c (Aux_w54_arith.ctrlSubConstInPlaceFn w c x) = x ∧
      Aux_w54_arith.ctrlSubConstInPlaceFn w c (Aux_w54_arith.ctrlAddConstInPlaceFn w c x) = x := by sorry
