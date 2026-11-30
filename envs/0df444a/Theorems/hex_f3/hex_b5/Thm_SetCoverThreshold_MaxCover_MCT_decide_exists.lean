-- Prove2me | Theorems.hex_f3.hex_b5.Thm_SetCoverThreshold_MaxCover_MCT_decide_exists
-- name    : SetCoverThreshold.MaxCover.MCT.decide_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:58.1242+00:00
-- url     : https://prove2.me/theorems/f3b52d5a-055b-5b12-b71b-15a540302258
-- title:
--   The final threshold comparison is polynomial time
-- statement:
--   Fix natural numbers $\ell,m,P,Q$. There is a polynomial-time computable (Complexitylib) function $h$ that, given a raw CNF formula with $M$ clauses and a bit string $t$, outputs the single bit
--
--   $$\Big[\,P\cdot (3M)^{\ell} m\;\le\;Q\cdot |t|\,\Big].$$
--
--   It is the last step of the decision procedure of Theorem 5.3: with $N=(3M)^\ell k^{2^\ell}$ points and the value $|t|$ returned by a hypothetical approximation algorithm, it compares $|t|$ with the threshold $(P/Q)N$, which lies strictly between $(1-1/e+\varepsilon/2)N$ and $(1-1/e+\varepsilon)N$.
-- source:
--   Feige 1998, A threshold of ln n for approximating set cover, J. ACM 45(4) 634–652, https://doi.org/10.1145/285055.285059, p. 649, proof of Theorem 5.3 (the reduction is polynomial for constant k and ℓ)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

namespace SetCoverThreshold.MaxCover.MCT

open CookPvsNP Turing.MultiTapeTM

theorem decide_exists (ℓ m P Q : ℕ) :
    ∃ h : List (List (Bool × ℕ)) × List Bool → List Bool,
      ComputableInPolyTime h (encPair (encList (encList (encPair encBool encUnary))) encBits) encBits ∧
      ∀ cl t, h (cl, t) = [decide (P * ((3 * cl.length) ^ ℓ * m) ≤ Q * t.length)] := by sorry

end SetCoverThreshold.MaxCover.MCT
