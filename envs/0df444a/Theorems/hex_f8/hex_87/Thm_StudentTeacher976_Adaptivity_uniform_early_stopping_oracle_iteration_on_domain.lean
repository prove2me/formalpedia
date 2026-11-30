-- Prove2me | Theorems.hex_f8.hex_87.Thm_StudentTeacher976_Adaptivity_uniform_early_stopping_oracle_iteration_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T13:42:01.308488+00:00
-- url     : https://prove2.me/theorems/f887bcb2-ccb6-5732-836e-cff3e5383b8f
-- title:
--   Uniform bounded-domain simulation with first-terminal stopping
-- statement:
--   Fix a hierarchy level $i$, uniform word functions $F,C\in\mathrm{FP}^{\Sigma_i^p}$, a pure polynomial-time preparation returning unary budget $T(x)$ and initial state $s_0(x)$, a domain $D$ and a polynomial bound on the original $F$-orbit on that domain. Let $S$ retain a state when the first bit of $C$ is true and otherwise apply $F$. There is one uniform function $G\in\mathrm{FP}^{\Sigma_i^p}$ with a global polynomial clock such that, for every $x\in D$,
--
--   $$G(x)=S^{T(x)}(s_0(x))=F^j(s_0(x))\quad\text{for some }j\le T(x).$$
--
--   Every earlier original state has false stopping bit, and either $j=T(x)$ or the returned state has true stopping bit. The domain need not be decidable, and no original orbit bound is assumed outside it. Correctness and the prefix certificate are asserted on $D$; the program is globally clocked on all raw inputs. Zero budgets are included. This is uniform bounded simulation with semantic-domain correctness and terminal stopping.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform students, Section3.1 pp20–21 bounded known-witness simulation and Algorithm1 terminal acceptance/rejection. Operational uniform realization using a semantic orbit bound without assuming global validity of raw encodings.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.uniform_early_stopping_oracle_iteration_on_domain (i : ℕ) (F C : Word → Word)
    (hF : InFP i F) (hC : InFP i C)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    let S : Word → Word := fun s => if (C s).headD false then s else F s
    ∃ G : Word → Word, InFP i G ∧ ∀ x∈D,
      G x=S^[(prep x).1] (prep x).2 ∧ ∃ j≤(prep x).1,
        G x=F^[j] (prep x).2 ∧
        (j=(prep x).1 ∨ (C (F^[j] (prep x).2)).headD false=true) ∧
        ∀ k<j,(C (F^[k] (prep x).2)).headD false=false := by sorry
