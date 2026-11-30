-- Prove2me | Theorems.hex_f8.hex_99.Thm_StudentTeacher976_Adaptivity_uniform_boolean_truth_table_closure
-- name    : StudentTeacher976.Adaptivity.uniform_boolean_truth_table_closure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:54:02.878409+00:00
-- url     : https://prove2.me/theorems/f899dda5-899b-5e7b-8ab1-31e02ccb5ae8
-- title:
--   Uniform oracle first bits admit every fixed Boolean truth table
-- statement:
--   For every hierarchy level $i$, every fixed Boolean function $b:\{0,1\}^2\to\{0,1\}$ and uniform word functions $F,G\in\mathrm{FP}^{\Sigma_i^p}$, the singleton-word function
--
--   $$x\longmapsto[b(\operatorname{head}_{\mathrm{false}}(F(x)),\operatorname{head}_{\mathrm{false}}(G(x)))]$$
--
--   belongs to $\mathrm{FP}^{\Sigma_i^p}$. The original functions may have different fixed oracles and global clocks. The resulting computation has one fixed same-level oracle program and a global polynomial clock on every word. The finite table is fixed before the input, and empty outputs are read as false. This includes the implication truth table used by the source verifier.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p19 verifier phi-prime(x,y,z)=phi(x,z) implies phi(x,y), pp20–21 finite witness checks and acceptance combinations; Section1.2.1 pp6–7 deterministic oracle conventions. Operational fixed Boolean truth-table composition of uniform first-bit computations.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_boolean_truth_table_closure (i : ℕ) (b : Bool → Bool → Bool) (F G : Word → Word)
    (hF : InFP i F) (hG : InFP i G) :
    InFP i (fun x => [b ((F x).headD false) ((G x).headD false)]) := by sorry
