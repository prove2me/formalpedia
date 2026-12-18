-- Prove2me | Theorems.hex_dc.hex_50.Thm_IdentifyControl_RawEncoding_fp_polytime
-- name    : IdentifyControl.RawEncoding.fp_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:03:01.618703+00:00
-- url     : https://prove2.me/theorems/dc507c00-4d70-5dc1-9b3c-200a0b778040
-- title:
--   The raw reductions of Theorems C.1 and C.2 are polynomial-time
-- statement:
--   The raw reductions of Theorems C.1 and C.2 run in polynomial time on codes.
--
--   Let $A$ be a finite nonempty alphabet with a binary code `ea`, and let $g$ map words over $A$ to raw DNF formulas $(n, m, \text{terms})$ in polynomial time. Then the two maps
--   $$
--   x \;\longmapsto\; \mathrm{enc}\bigl(\mathrm{mkFP}(\mathrm{s1}(\mathrm{rawpre}(g(x))),\ g(x)_1 + 2)\bigr),
--   \qquad
--   x \;\longmapsto\; \mathrm{enc}\bigl(\mathrm{mkFPId}(\mathrm{st2}(\mathrm{s1}(\mathrm{rawpre}(g(x)))),\ g(x)_1 + 2)\bigr)
--   $$
--   are polynomial-time computable in the `CookPvsNP` model. They send $x$ to the code of the Forbidden Pairs Path Interdiction instance of Theorem C.1, and of the identification instance of Theorem C.2, built from the formula $g(x)$ with budget $k = n + 2$.
--
--   Combined with a polynomial-time reduction of a $\Sigma^p_2$ language to $\exists\forall$-DNF satisfiability, this is the polynomial-time part of the hardness proofs of Theorems C.1 and C.2.
--
--   **Formalization Note** Polynomial time of $g$ is `ComputableInPolyTime` of the multitape library with the raw formula coded by `encPair encUnary (encPair encUnary (encList (encList eAtom)))`, where a literal is coded by `encPair encBool (encPair encUnary encBool)`.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proofs of Theorems C.1 (pp. 21-22) and C.2 (pp. 22-24); the constructions are those of the definitions IdentifyControl_PathInterdiction, IdentifyControl_ThreeCopies, IdentifyControl_RawEncoding and IdentifyControl_RawEncodingFP

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_6f.hex_3a.Def_IdentifyControl_Encoding
import Definitions.hex_35.hex_f2.Def_IdentifyControl_RawEncodingFP

set_option autoImplicit false

open IdentifyControl

namespace IdentifyControl.RawEncoding

theorem fp_polytime {A : Type} [Fintype A] [Nonempty A] (ea : A ↪ List Bool)
    (g : List A → Data)
    (hg : Turing.MultiTapeTM.ComputableInPolyTime g (Turing.MultiTapeTM.encList ea)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
          (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList
            (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encBool
              (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBool))))))) :
    CookPvsNP.PolyTimeComputable (fun x => (mkFP (s1 (rawpre (g x))) ((g x).1 + 2)).enc) ∧
      CookPvsNP.PolyTimeComputable (fun x => (mkFPId (st2 (s1 (rawpre (g x)))) ((g x).1 + 2)).enc) := by sorry

end IdentifyControl.RawEncoding
