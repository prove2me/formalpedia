-- Prove2me | Theorems.hex_f3.hex_1d.Thm_StudentTeacher976_Adaptivity_next_level_presentation_transfer
-- name    : StudentTeacher976.Adaptivity.next_level_presentation_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:46:55.202134+00:00
-- url     : https://prove2.me/theorems/f31d0b5e-9380-5872-ab45-8588d2d97771
-- title:
--   Exact-budget presentation transfer with one additional oracle level
-- statement:
--   Fix $i\ge0$ and a total binary-word search relation $R$. Let $Q$ be a faithful refutable presentation with test in $\Delta_{i+1}^p$, and let $P$ be any faithful presentation of the same relation with test in $\Delta_{i+2}^p$. Let $r,q$ be round and parallel-query functions, with $q$ polynomial-time computable on unary lengths. Suppose a uniform student $g\in\mathrm{FP}^{\Sigma_i^p}$ satisfies the shape and winning conditions for $Q$ at budgets $r,q$.
--
--   Then there is a uniform student in the next oracle class with exactly the same budgets for $P$:
--
--   $$
--   \operatorname{Win}_{Q,i}(g;r,q)
--   \quad\Longrightarrow\quad
--   \exists f\in\mathrm{FP}^{\Sigma_{i+1}^p}\;
--   \operatorname{Win}_{P,i+1}(f;r,q).
--   $$
--
--   Here the winning notation includes the prescribed candidate counts, polynomial answer bounds on legal histories, and rejection after the round budget. Both budget functions are evaluated at the same original raw input length, with the mission's length-one convention on the empty input. Neither round nor query counts increase, and no input padding changes their evaluation.
--
--   The only complexity increase in this interface is explicit: the resulting student uses a next-level Sigma oracle. No same-level arbitrary-presentation transfer, advice, or hardness conclusion is asserted. No computability assumption on $r$ is needed for this conditional student transformation; the parent selector upper bound separately assumes a polynomial-time round function to run the entire game in polynomial time.
--
--   **Formalization Note.** This is a derived higher-oracle transfer under Definitions1.1–1.2, rather than a separately numbered theorem of the pinned source. It does not replace the main theorem's unresolved same-level presentation bridge.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Definitions1.1–1.2 pp.6–7, and §3.1 pp.19–21 (simulation through an actual counterexample interface), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived higher-oracle transfer using bounded counterexample search and the mission’s Proved causal refutation-translation interface; bounded search follows Barak §16.1 Theorem16.1/Algorithm16.2, printedpp.503–505/PDFpp.3–5, https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.next_level_presentation_transfer (i : ℕ) (R : SearchRelation) (P : RefutablePresentation (i+1) R)
    (Q : RefutablePresentation i R) (r q : ℕ → ℕ) (hq : PolyTimeLength q)
    (g : Student) (hg : UniformStudent i g) (hs : StudentShape Q r q g)
    (hw : StudentWins Q r q g) :
    ∃ f : Student,UniformStudent (i+1) f ∧ StudentShape P r q f ∧ StudentWins P r q f := by sorry
