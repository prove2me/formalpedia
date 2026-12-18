-- Prove2me | Theorems.hex_e5.hex_33.Thm_OptCorrEqEFG_write_signed_payoffs
-- name    : OptCorrEqEFG.write_signed_payoffs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:23:36.658311+00:00
-- url     : https://prove2.me/theorems/e533dfe5-ef6a-50e8-a92c-e4531635012c
-- title:
--   Polynomial-time encoding of the signed payoff tables
-- statement:
--   From the integer matrices of a homogeneous bilinear system with positive dimensions, a polynomial-time map writes the three payoff tables of the signed game with welfare threshold zero. The input lists coefficients by equation, row, and column. Malformed input has empty output. For every valid system $S$,
--   $$
--   f(\operatorname{code}(S))=\operatorname{code}(G'_0(S),0).
--   $$
-- source:
--   Berthelsen and Hansen, On the Computational Complexity of Decision Problems about Multi-Player Nash Equilibria, https://arxiv.org/abs/2001.05196, Proposition 2, Definition 1, Lemma 1, Proposition 3 and Theorem 2, pp. 6–8.

import Definitions.hex_7b.hex_ce.Def_OptCorrEqEFG_BilinearGame
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
open OptCorrEqEFG OptCorrEqEFG.BilinearGame HZFixp.Main

theorem OptCorrEqEFG.write_signed_payoffs :
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      (∀ S : System, 0 < S.n → 0 < S.k → f (code S) =
        (encNashData (normal S) ++ FixpReciprocal.fRat 0).flatMap EFGData.symBits) ∧
      ∀ w, (¬ ∃ S : System, 0 < S.n ∧ 0 < S.k ∧ code S = w) → f w = [] := by sorry
