-- Prove2me | Theorems.hex_eb.hex_73.Thm_StudentTeacher976_Adaptivity_exact_length_total_search_normalization_preserves_uniform_and_advised_selectors
-- name    : StudentTeacher976.Adaptivity.exact_length_total_search_normalization_preserves_uniform_and_advised_selectors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:50:15.406036+00:00
-- url     : https://prove2.me/theorems/eb73d52b-9943-5217-880a-03b3b780fb8c
-- title:
--   Exact-length search normalization preserves uniform and advised selectors at every level
-- statement:
--   Let $T(x,y)$ be a total search relation whose encoded graph belongs to the original level-$i$ deterministic oracle class. Fix one polynomial $b$ bounding the length of EVERY valid answer:
--
--   $$\forall x\;\exists y\;T(x,y),\qquad T(x,y)\Longrightarrow |y|\le b(|x|).$$
--
--   There are a total relation $U$ with a graph in the SAME oracle class and pure polynomial-time pair programs $E,D$ such that every valid $U$-answer has exactly the prescribed length:
--
--   $$U(x,z)\quad\Longrightarrow\quad |z|=2b(|x|).$$
--
--   The original input $x$ is unchanged. On valid answers the encoding and decoding are mutually inverse:
--
--   $$T(x,y)\Longrightarrow
--   U(x,E(\langle x,y\rangle)),\quad
--   D(\langle x,E(\langle x,y\rangle)\rangle)=y,$$
--
--   $$U(x,z)\Longrightarrow
--   T(x,D(\langle x,z\rangle)),\quad
--   E(\langle x,D(\langle x,z\rangle)\rangle)=z.$$
--
--   Thus they give a bijection between the valid answer sets at each input. The programs are fixed before all inputs and belong to $\mathrm{FP}$ without an oracle. For EVERY hierarchy level $j$, both selector-existence equivalences hold:
--
--   $$U\text{ has an }\mathrm{FP}^{\Sigma_j^p}\text{ selector}
--   \quad\Longleftrightarrow\quad
--   T\text{ has one},$$
--
--   $$U\text{ has an }\mathrm{FP}^{\Sigma_j^p}/\mathrm{poly}\text{ selector}
--   \quad\Longleftrightarrow\quad
--   T\text{ has one}.$$
--
--   The same encoding and decoding work before the level is chosen. The construction includes the empty input, zero width, and all malformed machine-interface strings. It preserves selector complexity without adding an oracle level or advice.
--
--   This is an input-preserving task normalization with encoded answers. It does not assert that arbitrary Student–Teacher presentation budgets are invariant under this answer encoding; inverse behavior is specified on valid answer fibers.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.1 p.6 bounded answers and exact polynomial certificate lengths; §3.1 p.19 bounded witnesses; Appendix A pp.39–40 distinguishes raw input length from interface encodings. Derived exact-length total-search normal form using a length mask and padded payload, with explicit uniform and advised selector reductions. No Student–Teacher presentation-transfer claim is made.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.exact_length_total_search_normalization_preserves_uniform_and_advised_selectors (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ (U : SearchRelation) (E D : Word→Word),
      {s | ∃ x z,s=tup [x,z] ∧ U x z}∈Delta i ∧
      (∀ x,∃ z,U x z) ∧
      (∀ x z,U x z → z.length=(2*b).eval x.length) ∧
      InFP 0 E ∧ InFP 0 D ∧
      (∀ x y,T x y → U x (E (tup [x,y])) ∧ D (tup [x,E (tup [x,y])])=y) ∧
      (∀ x z,U x z → T x (D (tup [x,z])) ∧ E (tup [x,D (tup [x,z])])=z) ∧
      (∀ j : ℕ,
        (∃ F : Word→Word,InFP j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFP j G ∧ ∀ x,T x (G x))) ∧
      ∀ j : ℕ,
        (∃ F : Word→Word,InFPAdvice j F ∧ ∀ x,U x (F x)) ↔
        (∃ G : Word→Word,InFPAdvice j G ∧ ∀ x,T x (G x)) := by sorry
