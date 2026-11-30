-- Prove2me | Theorems.hex_f3.hex_15.Thm_StudentTeacher976_Adaptivity_polynomial_exception_count_advice_simulation
-- name    : StudentTeacher976.Adaptivity.polynomial_exception_count_advice_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:06:49.516324+00:00
-- url     : https://prove2.me/theorems/f315363d-73c3-554a-a838-2abfab92a74e
-- title:
--   Polynomial exception counts suffice for advised clocked-oracle simulation
-- statement:
--   Fix a level $i$, a Boolean oracle $O$, a finite oracle machine $M$, a polynomial clock $p$, and an arbitrary input domain $A$. Let $B$ be an original-level advised input-aware reply program. For each original input length $n$, suppose a finite list $C_n$ of query words satisfies one fixed polynomial count bound
--
--   $$
--   |C_n|\le c(n).
--   $$
--
--   At every actual query state of the original run on an input $x\in A$, before the clock expires, suppose that either $B(x,w)$ has the correct first bit $O(w)$ or the queried word $w$ belongs to $C_{|x|}$.
--
--   There are globally defined programs $D,G\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ such that
--
--   $$
--   D(x)=[\operatorname{accept}_p(M^O,x)],\qquad
--   G(x)=\operatorname{output}_p(M^O,x)\qquad(x\in A).
--   $$
--
--   No separate length bound on menu entries is required. The actual machine clock supplies the bound for every relevant query, and longer unused entries can be discarded when choosing advice. The count bound concerns exceptional query words across all relevant inputs of each original length, rather than separately within each run. The menus and oracle may be noncomputable; the domain need not be decidable.
--
--   The acceptance bit is false when the clocked result has no halting value. This finite-advice interface preserves the original input length and clock and makes no halting assumption.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.20–21, finite reference advice and polynomial-time simulation in Algorithm1. Derived clocked-oracle finite-advice interface: polynomial exception menus are an explicit hypothesis, with their relevant word lengths bounded by the published finite transition-table machine clock. Not a separately numbered source assertion and not a claim of arbitrary-presentation normalization.

import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.polynomial_exception_count_advice_simulation (i : ℕ) (B : Word → Word) (hB : AdviceComputations.InFPAdvice i B)
    (O : Oracle) (M : OTM) (p : Polynomial ℕ) (A : Set Word)
    (C : ℕ → List Word) (c : Polynomial ℕ)
    (hcount : ∀ n,(C n).length ≤ c.eval n)
    (hexceptions : ∀ x : Word,x∈A → ∀ t : ℕ,t < p.eval x.length →
      let cfg := M.runCfg O x t
      cfg.state=3 →
        (B (tup [x,OTM.readBits cfg.query cfg.qhi])).headD false=O (OTM.readBits cfg.query cfg.qhi) ∨
          OTM.readBits cfg.query cfg.qhi∈C x.length) :
    ∃ D G : Word → Word,AdviceComputations.InFPAdvice i D ∧ AdviceComputations.InFPAdvice i G ∧
      ∀ x,x∈A → D x=[(M.result O x (p.eval x.length)).getD false] ∧
        G x=M.output O x (p.eval x.length) := by sorry
