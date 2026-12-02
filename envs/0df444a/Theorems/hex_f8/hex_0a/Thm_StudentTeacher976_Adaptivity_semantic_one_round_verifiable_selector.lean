-- Prove2me | Theorems.hex_f8.hex_0a.Thm_StudentTeacher976_Adaptivity_semantic_one_round_verifiable_selector
-- name    : StudentTeacher976.Adaptivity.semantic_one_round_verifiable_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:28:55.394949+00:00
-- url     : https://prove2.me/theorems/f80ab83f-47b2-54e1-8b88-5b45a67e59a4
-- title:
--   A one-round game for a verifiable relation yields a uniform selector
-- statement:
--   Fix a hierarchy level $i$ and a binary-word relation $R$. Assume that its encoded graph is decidable at the original oracle level:
--
--   $$\{\langle x,y\rangle:R(x,y)\}\in\Delta_{i+1}^p.$$
--
--   Let $q$ be any natural-valued query function. If $R$ admits a uniform shaped winning one-round Student–Teacher game, through any faithful refutable presentation of that same relation, then it has a uniform selector:
--
--   $$R\in\mathrm{ST}^{\Sigma_i^p}[1,q]\quad\Longrightarrow\quad
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\ \forall x\ R(x,F(x)).$$
--
--   No separate computability or positivity hypothesis on $q$ is needed for this implication. The supplied uniform student already computes its first batch. Its presentation and reply-width polynomial may be arbitrary; the graph-decider hypothesis concerns the underlying relation itself and is additional to having a refutable presentation. The theorem includes the empty input and zero certificate widths.
--
--   This isolates the presentation-independent static case of Definition1.2. It does not apply the static quantifier step to adaptive prefixes, and it does not infer an original-level graph decider from refutability alone.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7: a first simultaneous batch is fixed before independently universal current replies. Derived one-round selector consequence for relations whose graphs are original-level decidable; §3.1 p20 normalization also uses original-level witness validation within a finite candidate pool. No extension of the static argument to arbitrary adaptive histories is assumed.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.semantic_one_round_verifiable_selector (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (q : ℕ→ℕ) (hgame : R∈ST i (fun _ => 1) q) :
    ∃ F : Word→Word,InFP i F ∧ ∀ x,R x (F x) := by sorry
