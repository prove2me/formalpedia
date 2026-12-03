-- Prove2me | Theorems.hex_fa.hex_76.Thm_HKOT23_BHH_patternControlUnitary_entry
-- name    : HKOT23.BHH.patternControlUnitary_entry
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:59:42.792931+00:00
-- url     : https://prove2.me/theorems/fa764a3b-d65a-5701-abe6-c1bd9cc838d7
-- title:
--   Matrix entries of a pattern-controlled single-qubit gate
-- statement:
--   Let $n\in\mathbb N$, let $p,r,s\in\{0,1\}^n$ be control strings, let $U\in\mathrm U(2)$, and let $t,u\in\{0,1\}$ be target bits. For the gate $C_p(U)$ that applies $U$ exactly on control pattern $p$,
--   $$C_p(U)_{(t,r),(u,s)}=\begin{cases}U_{tu},&r=s=p,\\\delta_{tu},&r=s\ne p,\\0,&r\ne s.\end{cases}$$
--
--   This is the concrete entry formula for the controlled gate used in the basis-permutation construction.
-- source:
--   Local Lean source: `Solutions/HKOT23PatternControlledGate.lean`, lines 68–84 (module `Solutions.HKOT23PatternControlledGate`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_e1.hex_76.Def_HKOT23Verified_HKOT23BlockDiagonalNorm
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.patternControlUnitary_entry {n : ℕ} (pat r s : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) (t u : Bool) :
    (HKOT23.BHH.patternControlUnitary pat U).val (Fin.cons t r) (Fin.cons u s)=
      if r=s then (if r=pat then U.val t u else (1:Matrix Bool Bool ℂ) t u) else 0 := by sorry
