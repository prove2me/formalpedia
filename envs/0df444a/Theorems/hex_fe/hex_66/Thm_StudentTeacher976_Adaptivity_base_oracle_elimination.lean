-- Prove2me | Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
-- name    : StudentTeacher976.Adaptivity.base_oracle_elimination
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:37:01.010919+00:00
-- url     : https://prove2.me/theorems/fe660260-b8d8-5556-a745-33745c01f1b2
-- title:
--   Base-level oracle computations admit pure polynomial-time realizers
-- statement:
--   This is the native-machine form of polynomial-time oracle elimination at the base level. Use the mission's finite transition-table oracle machines and the published ordinary multitape Turing-machine model, with their standard bit encodings.
--
--   1. If a Boolean oracle $O$ recognizes a language in $\Sigma_0^p=\mathrm P$, then an ordinary polynomial-time multitape program computes its Boolean value on every word.
--   2. If a word function belongs to $\mathrm{FP}^{\Sigma_0^p}$, then an ordinary polynomial-time multitape program computes the same complete output word on every input:
--
--   $$
--   O\in\mathrm P\Longrightarrow O\text{ has a pure polynomial-time realizer},
--   \qquad
--   f\in\mathrm{FP}^{\mathrm P}\Longrightarrow f\in\mathrm{FP}.
--   $$
--
--   The programs and polynomial bounds are fixed before all inputs. No advice or input promise is used. The pure realizers use the library's tidy implementation form.
--
--   This standard simulation connects the base-level oracle convention in Definition1.2 to AppendixA's ordinary polynomial-time length computation. It also supplies a reusable bridge between the mission's explicit oracle runs and the pure multitape model. The operational proof follows polynomial-time oracle substitution, with exact output preservation.
-- source:
--   Daniel Gottesman, CMSC858L Quantum Complexity, Spring2023, Notes Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p4, Definition3 and following P^P=P substitution proof; functional and explicit-machine form. Used for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 at level0 and AppendixA pp39–40 polynomial-time length computation.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open StudentTeacher976.Adaptivity QAdvFew.PoQOracle Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.base_oracle_elimination :
    (∀ O : Oracle, {x | O x = true} ∈ StudentTeacher976.Adaptivity.Sigma 0 →
      ComputableTidilyInPolyTime O encBits encBool) ∧
    (∀ f : Word → Word, InFP 0 f →
      ComputableTidilyInPolyTime f encBits encBits) := by sorry
