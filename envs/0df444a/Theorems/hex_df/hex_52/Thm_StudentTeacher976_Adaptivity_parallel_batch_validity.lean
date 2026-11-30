-- Prove2me | Theorems.hex_df.hex_52.Thm_StudentTeacher976_Adaptivity_parallel_batch_validity
-- name    : StudentTeacher976.Adaptivity.parallel_batch_validity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:54.999427+00:00
-- url     : https://prove2.me/theorems/df5245ee-4171-59fb-b53d-0e397a09aded
-- title:
--   A simultaneous batch passes every reply vector exactly when it contains a valid answer
-- statement:
--   Let $R$ have a refutable presentation with test $\varphi$ and reply width $b(|x|)$. Fix an input $x$ and a finite batch of $q$ proposed answers, indexed as $C_0,\ldots,C_{q-1}$. Then
--
--   $$
--   \bigl[\forall (z_0,\ldots,z_{q-1})\in(\{0,1\}^{b(|x|)})^q,
--   \;\exists j<q:\varphi(x,C_j,z_j)\bigr]
--   \quad\Longleftrightarrow\quad
--   \exists j<q:\ R(x,C_j).
--   $$
--
--   The replies to different candidates are independently universally quantified. Empty batches and zero-width certificates are included. No computational assumption is imposed on the batch or the teacher. Only the first $q$ values of the formal indexing function $C$ are used.
--
--   This equivalence isolates the semantic content of one simultaneous batch in Definition1.2. At the final round it converts universal success against current replies into validity of a candidate, without computing the teacher's choices.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7, independent current replies and the parallel winning disjunction; §3.1 p.20, terminal validity in the normalized game. Exact finite-batch consequence of the presentation representation equivalence.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.parallel_batch_validity {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (x : Word) (C : ℕ → Word) (q : ℕ) :
    (∀ B : List Word,B.length=q →
      (∀ z∈B,z.length=P.refutationLength.eval x.length) →
      ∃ j,j<q ∧ P.test x (C j) (B.getD j [])) ↔
      ∃ j,j<q ∧ R x (C j) := by sorry
