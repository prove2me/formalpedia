-- Prove2me | Theorems.hex_fa.hex_a7.Thm_StudentTeacher976_Adaptivity_hierarchy_advice_containment_iff_conditional_advised_bounded_search
-- name    : StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_conditional_advised_bounded_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:02:52.68577+00:00
-- url     : https://prove2.me/theorems/faa7e6b1-d4c7-565c-bcaa-74fd961017c9
-- title:
--   Decision advice containment is equivalent to conditional advised bounded search
-- statement:
--   Fix $i\ge0$. The decision containment
--
--   $$\Sigma_{i+1}^p\subseteq\Delta_{i+1}^p/\mathrm{poly}$$
--
--   holds if and only if every conditional bounded witness problem with an original-level advised verifier has original-level advised detection and search.
--
--   More precisely, for every predicate $W(x,w)$ whose canonical pair graph belongs to $\Delta_{i+1}^p/\mathrm{poly}$, and every polynomial $b\in\mathbb N[X]$, there exist
--
--   $$D,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$$
--
--   such that for every $x$,
--
--   $$|G(x)|=b(|x|),$$
--
--   $$D(x)_0=1\quad\Longleftrightarrow\quad
--   \exists w\in\{0,1\}^{b(|x|)}\ W(x,w),$$
--
--   $$D(x)_0=1\quad\Longrightarrow\quad W(x,G(x)).$$
--
--   The first output bit defaults to false. Each function has one fixed globally clocked oracle program and one polynomially bounded advice word per original input length. No totality or witness-existence hypothesis is imposed on $W$.
--
--   This identifies the exact fixed-level decision condition for lowering conditional advised bounded search to the original oracle level. It is stronger in scope than a principle concerning only total search relations: the existence detector must also handle inputs with no witness. The theorem does not infer decision containment from the mission's hardness assumption.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Theorem1.4 p7 fixed-level decision containment/hardness, Definitions1.1–1.2 pp6–7 exact padded witnesses and original oracle classes, §3.1 pp20–21 bounded witness verification with fixed length-uniform advice. Derived exact criterion combining the previously formalized advised next-level bounded-search upper bound, decision/function containment and Sigma witness presentations. Conditional existence detection is explicit; this is not the main unbounded-round separation.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.hierarchy_advice_containment_iff_conditional_advised_bounded_search (i : ℕ) :
    (StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) ↔
      ∀ (W : Word→Word→Prop),{s | ∃ x w,s=tup [x,w] ∧ W x w}∈DeltaPoly i →
        ∀ b : Polynomial ℕ,∃ D G : Word→Word,InFPAdvice i D ∧ InFPAdvice i G ∧
          ∀ x,(G x).length=b.eval x.length ∧
            ((D x).headD false=true ↔ ∃ w : Word,w.length=b.eval x.length ∧ W x w) ∧
            ((D x).headD false=true → W x (G x)) := by sorry
