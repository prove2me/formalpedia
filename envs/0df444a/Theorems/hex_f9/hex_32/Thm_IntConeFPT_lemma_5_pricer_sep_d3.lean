-- Prove2me | Theorems.hex_f9.hex_32.Thm_IntConeFPT_lemma_5_pricer_sep_d3
-- name    : IntConeFPT.lemma_5_pricer_sep_d3
-- status  : Proved
-- author  : @ohnesorgefelix
-- created : 2026-11-30T10:19:54.536156+00:00
-- url     : https://prove2.me/theorems/f9328e3b-3697-5e96-b9c2-edbd9668726c
-- title:
--   Lemma 5, separation oracle — perturbed integer pricing with cost values, from Lemma 29 (separated cost values) ($d^3$ bound)
-- statement:
--   Variant of `IntConeFPT.lemma_5_pricer_sep` with the oracle time bound $2^{C d^3}\cdot L^C$ (`oracleBound3`) in place of $2^{C d^2\log_2(d+1)}\cdot L^C$; it rests on the $d^3$ version of Lemma 29 (`IntConeFPT.lemma_29_d3`).
--
--   Let $I$ be a valid instance, $t$ a type and $r$ a residue with $S^{(t)}_r\ne\emptyset$, and let
--   $$p(x)=\Bigl\|\frac{x-r}{2^d}\Bigr\|_2^2 .$$
--   There are a constant $C$ and a deterministic algorithm that, given $(I,t,r)$, a rational $\varepsilon\ge0$ and $a=(a_x,a_u)\in\mathbb Q^d\times\mathbb Q^k$, returns a rational fiber vertex $(x,u)\in V^{(t)}_r$ together with the values $f^{(t)}(x)$ and $p(x)$, such that
--   $$
--   f^{(t)}(x)+\varepsilon p(x)-\langle a,(x,u)\rangle\ \le\ f^{(t)}(x')+\varepsilon p(x')-\langle a,(x',u')\rangle\qquad\text{for all }(x',u')\in S^{(t)}_r .
--   $$
--   The answer has encoding length at most $|\mathrm{enc}(I,t,r)|^C$ (independent of $\varepsilon$ and $a$), and the algorithm halts within $2^{Cd^3}\cdot L^C$ steps, where $L$ is the length of the input.
--
--   This is the strong separation oracle for the dual (3.1b) used in the proof of Lemma 5, for both the original cost ($\varepsilon=0$) and the perturbed cost $\tilde f=f+\varepsilon p$. It follows from Lemma 29 applied to the instance whose cost polynomial is $f^{(t)}+\varepsilon p$, which is again convex, together with exact evaluation of $f^{(t)}$ and $p$ at the returned integer point.
--
--   **Formalization Note.** The input is `encLocal I t r ++ encRat ε ++ [3] ++ encVec a_x ++ encVec a_u`, and the output is `encGen x u ++ encRat (f x) ++ encRat (p x) ++ [3]`. This is the oracle format of `IntConeFPT.lex_column_generation` with context `encLocal I t r`.
--
--   **Corrected answer format.** This is the corrected version of `IntConeFPT.lemma_5_pricer`. In the word that reports a generator $(x,u)$ together with the two cost values $c_q$ and $s_q$, the two values are separated by the symbol $3$: the word is $\mathrm{enc}(x,u)\,\mathrm{enc}(c_q)\,3\,\mathrm{enc}(s_q)\,3$. In the original statement the two encodings are concatenated directly, and that word is not uniquely decodable: the pairs $(c_q,s_q)=(1,-2)$ and $(\tfrac13,1)$ have the same encoding $0\,1\,2\,1\,1\,0\,1\,2\,1$. Apart from the separator the statement is unchanged.
-- source:
--   Jansen–Ohnesorge–Schumacher, A Constructive FPT Algorithm for Integer Cone Optimization with Convex Costs, arXiv:2609.31328 (preprint), proof of Lemma 5, Section B.1, pp.35–36: the separation oracle (B.1) via Lemma 29, also for the perturbed cost f̃ = f + εp ("The quadratic p is convex, so f̃ satisfies the discrete Jensen inequality … all pricing and LP operations for the perturbed cost have the same running-time bound") Corrected version of Prove2Me theorem IntConeFPT.lemma_5_pricer (9d8c01e2-200b-40dc-be54-29e1b0b7baa4): separator between the two reported cost values.

import Mathlib
import Definitions.hex_10.hex_1d.Def_OnlineCRS_Combine_Sym
import Definitions.hex_a4.hex_d1.Def_OnlineCRS_Combine_encNat
import Definitions.hex_d9.hex_2f.Def_OnlineCRS_Combine_encInt
import Definitions.hex_76.hex_57.Def_OnlineCRS_Combine_encRat
import Definitions.hex_bd.hex_d4.Def_OnlineCRS_Combine_encVec
import Definitions.hex_7d.hex_b2.Def_IntConeFPT_Machine
import Definitions.hex_f1.hex_74.Def_IntConeFPT_oracleBound3
import Definitions.hex_46.hex_bc.Def_IntConeFPT_Instance
import Definitions.hex_13.hex_0a.Def_IntConeFPT_Problem
import Definitions.hex_29.hex_6f.Def_IntConeFPT_Residue
import Definitions.hex_f5.hex_46.Def_IntConeFPT_Formulation

open OnlineCRS.Combine

namespace IntConeFPT

theorem lemma_5_pricer_sep_d3 :
    ∃ C : ℕ, ∃ P : Machine, ∀ I : Instance, I.Valid →
      ∀ (t : Fin I.τ) (r : Residue I.d), (I.Sr t r).Nonempty →
      ∀ (ε : ℚ), 0 ≤ ε → ∀ (ax : Fin I.d → ℚ) (au : Fin I.k → ℚ),
        let p : (Fin I.d → ℝ) → ℝ := fun x => ∑ i, ((x i - ((r i : ℕ) : ℝ)) / 2 ^ I.d) ^ 2
        let q := encLocal I t r ++ encRat ε ++ [3] ++ encVec ax ++ encVec au
        ∃ (x : Fin I.d → ℤ) (u : Fin I.k → ℚ) (cq sq : ℚ),
          ratGen x u ∈ I.Vr t r ∧ (cq : ℝ) = I.f t (fun i => (x i : ℝ)) ∧
          (sq : ℝ) = p (fun i => (x i : ℝ)) ∧
          (∀ g ∈ I.Sr t r, (cq : ℝ) + (ε : ℝ) * sq - pairing (ratPair ax au) (ratGen x u).toReal ≤
            I.f t (fun i => (g.1 i : ℝ)) + (ε : ℝ) * p (fun i => (g.1 i : ℝ)) -
              pairing (ratPair ax au) g.toReal) ∧
          (encGen x u ++ encRat cq ++ [3] ++ encRat sq ++ [3]).length ≤ (encLocal I t r).length ^ C ∧
          RunsWithin P q (encGen x u ++ encRat cq ++ [3] ++ encRat sq ++ [3])
            (oracleBound3 C I.d q.length) := by sorry

end IntConeFPT
