-- Prove2me | Theorems.hex_ed.hex_d1.Thm_LinMatroidSecretary_Online_opt_facts
-- name    : LinMatroidSecretary.Online.opt_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:26.039046+00:00
-- url     : https://prove2.me/theorems/edd1a58c-95de-4392-82e9-1bd128e4c004
-- title:
--   Linear matroid closure is the span; OPT is independent
-- statement:
--   Let $F$ be a field, $V$ an $F$-vector space, and $v:\iota\to V$ a vector family indexed by a finite, totally ordered set $\iota$ (the value order: larger is better). Let $M(v)$ be the linear matroid of $v$ on the ground set $\iota$: a set $I\subseteq\iota$ is independent iff the family $(v_e)_{e\in I}$ is linearly independent. For $Y\subseteq\iota$ let $\mathrm{OPT}(Y)$ be the greedy optimum of $Y$, i.e. the set of $e\in Y$ that are not in the matroid closure of $\{q\in Y: e<q\}$.
--
--   1. The ground set of $M(v)$ is all of $\iota$.
--   2. For every $S\subseteq\iota$ and $x\in\iota$,
--   $$x\in\mathrm{cl}_{M(v)}(S)\iff v_x\in\langle v_s : s\in S\rangle .$$
--   3. Consequently, for every finite $Y\subseteq\iota$,
--   $$\mathrm{OPT}(Y)=\{e\in Y:\ v_e\notin\langle v_q: q\in Y,\ e<q\rangle\}.$$
--   4. $\mathrm{OPT}(Y)$ is independent: $(v_e)_{e\in\mathrm{OPT}(Y)}$ is linearly independent.
--
--   These facts identify the matroid-theoretic objects of the paper (closure, greedy basis) with linear-algebraic ones (span), which is how the paper uses them in §2–§3: an element of $\mathrm{OPT}(X)$ is not a loop, and $|\mathrm{OPT}(X)\cap L|\le\dim L$ for every subspace $L$.
-- source:
--   K. Bérczi, S. Dughmi, V. Livanos, J. Soto, V. Verdugo, The Strong Secretary Conjecture is True for Linear Matroids, STOC 2027 submission #608, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/608.pdf, §1 (PDF p. 3) and §2.1 (PDF p. 7) definitions of OPT and the linear matroid; used in §3 (PDF pp. 14-16)

import Mathlib
import Definitions.hex_6f.hex_5f.Def_LinMatroidSecretary_Online_Setting

namespace LinMatroidSecretary.Online

/-- Closure in the linear matroid of a vector family is the span, the greedy optimum `OPT(Y)` is
the set of elements of `Y` whose vector is not spanned by the vectors of the better elements of
`Y`, and `OPT(Y)` is independent. -/
theorem opt_facts {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → V) :
    (linMatroid (F := F) v).E = Set.univ ∧
    (∀ (S : Set ι) (x : ι),
      x ∈ (linMatroid (F := F) v).closure S ↔ v x ∈ Submodule.span F (v '' S)) ∧
    (∀ (Y : Finset ι) (e : ι),
      e ∈ OPT F v Y ↔ e ∈ Y ∧ v e ∉ Submodule.span F (v '' {q | q ∈ Y ∧ e < q})) ∧
    (∀ Y : Finset ι, LinearIndepOn F v (OPT F v Y : Set ι)) := by sorry

end LinMatroidSecretary.Online
