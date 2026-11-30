-- Prove2me | Theorems.hex_fb.hex_37.Thm_SetCoverThreshold_SetCover_SCT_G2core_exists
-- name    : SetCoverThreshold.SetCover.SCT.G2core_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:00.805193+00:00
-- url     : https://prove2.me/theorems/fb378a76-9a54-5b7c-992a-3ed09cb62b2b
-- title:
--   The explicit set-cover instance is polynomial-time computable
-- statement:
--   For constants $C,t,k$ there is a polynomial-time computable function $G$ such that for every raw formula $cl$ with $M$ clauses, every $p$ and every table $T$, if
--   $$(8M+8)^{\ell}\le p,\qquad \ell = 2^t C\lfloor\log_2\lfloor\log_2 p\rfloor\rfloor,$$
--   then $G(cl,p,T)$ is the bit code of the encoding of the explicit set-cover instance $\mathrm{rawInst}(cl,\ell,k,\mathrm{hcode}_t,T,|T|)$ of Feige's Section 4.
--
--   The size hypothesis says that the instance has size polynomial in $p$.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, the reduction, p. 645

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

/-- the instance builder on raw data. -/
theorem G2core_exists (C t k : ℕ) :
    ∃ G : (List (List (Bool × ℕ)) × ℕ × List (List ℕ)) → List Bool,
      ComputableInPolyTime G (encPair (encList (encList (encPair encBool encUnary))) (encPair encUnary (encList (encList encUnary)))) encBits ∧
      ∀ cl p T, (8 * cl.length + 8) ^ ell C t p ≤ p →
        G (cl, p, T) = encOB (rawInst cl (ell C t p) k (hcodeRaw t) T T.length).encode := by sorry

end SetCoverThreshold.SetCover.SCT
