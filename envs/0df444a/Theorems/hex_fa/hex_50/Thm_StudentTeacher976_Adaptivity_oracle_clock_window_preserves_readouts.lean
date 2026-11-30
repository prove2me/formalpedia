-- Prove2me | Theorems.hex_fa.hex_50.Thm_StudentTeacher976_Adaptivity_oracle_clock_window_preserves_readouts
-- name    : StudentTeacher976.Adaptivity.oracle_clock_window_preserves_readouts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T10:16:32.715447+00:00
-- url     : https://prove2.me/theorems/fa508477-c3d2-5ab5-897b-f2811777495d
-- title:
--   One clock window preserves both tape readouts throughout the run
-- statement:
--   Fix an actual finite transition-table oracle machine $M$, any Boolean oracle $O$, an input $x$, a deadline $T$, and a time $t\le T$. Put
--
--   $$R=|x|+T+1.$$
--
--   At every such time both heads lie within $[-R,R]$, and both recorded right boundaries are at most $R$. Reading either tape from zero through the same fixed boundary $R$ yields its actual current bit prefix:
--
--   $$\operatorname{read}(\mathrm{work}_t,R)=\operatorname{read}(\mathrm{work}_t,\mathrm{whi}_t),\qquad
--   \operatorname{read}(\mathrm{query}_t,R)=\operatorname{read}(\mathrm{query}_t,\mathrm{qhi}_t).$$
--
--   Thus one deadline-dependent finite window supplies exact readouts throughout the run, including empty inputs, time zero and configurations that have not halted. This supports uniform finite configuration encodings and clocked oracle simulation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and AppendixA pp39–40, actual polynomial-clock oracle computations. Operational finite-window supporting lemma for the published OTM run and reader definitions. Clocked substitution context: Gottesman, CMSC858L Spring2023 Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, Section9.4 p4.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_clock_window_preserves_readouts (M : OTM) (O : Oracle) (x : Word) (T t : ℕ) (ht : t≤T) :
    let R := x.length+T+1;
    let c := M.runCfg O x t;
    -(R : ℤ) ≤ c.wh ∧ c.wh ≤ R ∧
    -(R : ℤ) ≤ c.qh ∧ c.qh ≤ R ∧ c.whi ≤ R ∧ c.qhi ≤ R ∧
    OTM.readBits c.work R=OTM.readBits c.work c.whi ∧
    OTM.readBits c.query R=OTM.readBits c.query c.qhi := by sorry
