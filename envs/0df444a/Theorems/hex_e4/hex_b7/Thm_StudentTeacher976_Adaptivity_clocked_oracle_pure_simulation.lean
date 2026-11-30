-- Prove2me | Theorems.hex_e4.hex_b7.Thm_StudentTeacher976_Adaptivity_clocked_oracle_pure_simulation
-- name    : StudentTeacher976.Adaptivity.clocked_oracle_pure_simulation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:27:35.659567+00:00
-- url     : https://prove2.me/theorems/e4b790eb-79e8-44e2-a246-6de5ab29d234
-- title:
--   Clocked oracle runs admit pure polynomial-time simulation
-- statement:
--   Let $O$ be a Boolean oracle with an ordinary polynomial-time multitape realization. Fix a finite transition-table oracle machine $M$ and a polynomial clock $p$. For each raw input word $x$, run the actual $O$-oracle machine for $p(|x|)$ steps. Define
--
--   $$
--   F(x)=\begin{cases}
--   \text{the Boolean result of }M,&\text{if it has halted by the deadline},\\
--   \text{false},&\text{otherwise},
--   \end{cases}
--   \qquad
--   G(x)=\text{the output-tape word at that deadline}.
--   $$
--
--   Both functions have pure polynomial-time multitape realizers:
--
--   $$
--   F\in\mathrm P,\qquad G\in\mathrm{FP}.
--   $$
--
--   The simulation preserves the exact Boolean result convention and the exact output word, on every input string. No halting hypothesis on the original machine is needed, since the run is bounded by the supplied clock. All programs and polynomial bounds are fixed before the input.
--
--   This is the clocked operational form of polynomial-time oracle substitution. It supplies the machine-model bridge used when Definition1.2's base-level oracle computations are implemented by ordinary polynomial-time routines, including AppendixA's length computations.
-- source:
--   Daniel Gottesman, CMSC858L Quantum Complexity, Spring2023, Notes Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p4, Definition3 and following P^P=P substitution proof, clocked functional form. Operational bridge for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and AppendixA pp39–40.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.clocked_oracle_pure_simulation (O : Oracle)
    (hO : ComputableTidilyInPolyTime O encBits encBool) (M : OTM) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime
      (fun x : Word => (M.result O x (p.eval x.length)).getD false) encBits encBool ∧
    ComputableTidilyInPolyTime
      (fun x : Word => M.output O x (p.eval x.length)) encBits encBits := by sorry
