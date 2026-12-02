-- Prove2me | Theorems.hex_eb.hex_f3.Thm_StudentTeacher976_Adaptivity_winning_iff_index_local_next_level_refuters
-- name    : StudentTeacher976.Adaptivity.winning_iff_index_local_next_level_refuters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:51:17.533485+00:00
-- url     : https://prove2.me/theorems/ebf38b81-fd70-5df7-bd86-c428d36f5f9d
-- title:
--   Individual next-level refuters already characterize winning
-- statement:
--   Let $P$ faithfully present a total search relation $R$ at hierarchy level $i$, and let $f$ be a student with round and query functions $r,q$. A refuter $Z(x,t,j,y)$ sees only the input $x$, the round $t$, the query position $j$ and that position's current candidate $y$. It receives neither the actual preceding reply history nor the other simultaneous candidates. Require one global machine
--
--   $$T\in\mathrm{FP}^{\Sigma_{i+1}^p},\qquad
--   T(\langle x,1^{t+1},1^{j+1},y\rangle)=Z(x,t,j,y),$$
--
--   and exact legality and pointwise honesty at every input:
--
--   $$|Z(x,t,j,y)|=c_P(|x|),\qquad
--   P(x,y,Z(x,t,j,y))\ \Longrightarrow\ R(x,y).$$
--
--   For such a refuter, define its actual reply history by simultaneous positionwise responses:
--
--   $$H_Z(x,0)=\varnothing,$$
--
--   $$H_Z(x,t+1)=H_Z(x,t)\mathbin{\frown}
--   \left[\bigl(Z(x,t,j,f(x,t,H_Z(x,t))_j)\bigr)_{j<q(n_*)}\right],
--   \qquad n_*=\max\{1,|x|\}.$$
--
--   Then
--
--   $$\operatorname{StudentWins}_P(r,q,f)\quad\Longleftrightarrow\quad
--   \forall Z\text{ satisfying these conditions}\ \forall x\ \exists t<r(n_*)\ \exists j<q(n_*)\ R\bigl(x,f(x,t,H_Z(x,t))_j\bigr).$$
--
--   Thus these next-level refuters, whose replies depend on individual candidates and their positions, already characterize complete-history winning. The theorem retains awareness of both the round and the query index. It covers zero resources and uses the published default indexing for candidate positions; it assumes no student uniformity, shape or resource-function complexity.
--
--   This is an adversary normal form for the operational game. Its oracle level is explicitly $i+1$; it gives no original-level refutation procedure or presentation translator.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (complete reply-history quantification and causal simultaneous-query games), §3.1 p20 (fixing a teacher and its finite execution). Derived adversary normal form using finite honest-teacher interpolation and one-higher-level refutation search. Awareness of the round and query index and the next-level oracle remain explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.winning_iff_index_local_next_level_refuters (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ Z : Word→ℕ→ℕ→Word→Word,
        (∃ T : Word→Word,InFP (i+1) T ∧ ∀ x t j y,
          T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) →
        (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
          (P.test x y (Z x t j y) → R x y)) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [(List.range (resource q x.length)).map
              (fun j => Z x t j ((f x t past).getD j []))])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := by sorry
