-- Prove2me | Theorems.hex_ea.hex_54.Thm_SetCoverThreshold_SetCover_SCT_logLogTime_of_qp
-- name    : SetCoverThreshold.SetCover.SCT.logLogTime_of_qp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:01.038129+00:00
-- url     : https://prove2.me/theorems/ea549a53-ddbb-5967-a0e1-6c55d4c39d75
-- title:
--   A quasi-polynomial time indicator gives membership in TIME(n^{O(log log n)})
-- statement:
--   Let $L$ be a language over a finite alphabet and let $\chi$ be a function computable within $\mathrm{qbound}(c,|x|)$ steps by a one-tape machine, such that for every word $x$
--   $$x\in L \iff \chi(x)=[\mathrm{true}].$$
--   Then $L\in\mathrm{TIME}(n^{O(\log\log n)})$ in the sense of the definition `LogLogTime`.
--
--   This turns a quasi-polynomial-time computable indicator function into a decider.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 1, p. 636

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

theorem logLogTime_of_qp {Sym : Type} [Fintype Sym] (L : Lang Sym) (χ : List Sym → List Bool)
    (hχ : QPComputable χ) (h : ∀ x, x ∈ L ↔ χ x = [true]) : L ∈ LogLogTime Sym := by sorry

end SetCoverThreshold.SetCover.SCT
