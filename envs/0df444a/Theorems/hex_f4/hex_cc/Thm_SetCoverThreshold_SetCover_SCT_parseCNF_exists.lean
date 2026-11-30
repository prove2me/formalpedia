-- Prove2me | Theorems.hex_f4.hex_cc.Thm_SetCoverThreshold_SetCover_SCT_parseCNF_exists
-- name    : SetCoverThreshold.SetCover.SCT.parseCNF_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:58.460548+00:00
-- url     : https://prove2.me/theorems/f4ccbd13-2b17-566e-9ec1-3e10158f7f6e
-- title:
--   Polynomial-time parser for bit-coded CNF formulas
-- statement:
--   There is a function $p_Y$ from bit strings to raw CNF formulas (lists of clauses, each a list of pairs (sign, variable) with variables in unary), computable in polynomial time with respect to the Complexitylib encodings, such that for every CNF formula $F$
--   $$p_Y\big(\mathrm{bits}(\mathrm{enc}(F))\big)=F,$$
--   where $\mathrm{enc}$ is Cook's encoding of CNF formulas and $\mathrm{bits}$ replaces each of its four symbols by a 2-bit code.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Cook encoding of CNF formulas, used in Section 2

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

theorem parseCNF_exists : ∃ pY : List Bool → List (List (Bool × ℕ)),
    ComputableInPolyTime pY encBits (encList (encList (encPair encBool encUnary))) ∧ ∀ F : CNF, pY ((encodeCNF F).flatMap satBits) = F := by sorry

end SetCoverThreshold.SetCover.SCT
