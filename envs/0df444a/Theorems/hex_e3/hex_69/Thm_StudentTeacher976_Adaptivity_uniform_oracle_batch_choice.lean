-- Prove2me | Theorems.hex_e3.hex_69.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_choice
-- name    : StudentTeacher976.Adaptivity.uniform_oracle_batch_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T12:31:25.712133+00:00
-- url     : https://prove2.me/theorems/e369ec52-d262-5eaa-afc0-9681c9ccf384
-- title:
--   Uniform selection of the first passing supplied candidate
-- statement:
--   For a uniform function $F\in\mathrm{FP}^{\Sigma_i^p}$ there is a uniform same-level function $G$ satisfying, for every supplied word list $\ell$ and fallback word $d$,
--
--   $$G(\langle d,\langle\ell\rangle\rangle)=\operatorname{head}_d\bigl(\operatorname{filter}_{w\mapsto\operatorname{head}_{\mathrm{false}}(F(w))}(\ell)\bigr).$$
--
--   The output is the first passing supplied word, or the fallback if none passes. Order, repetitions and empty strings are retained. One fixed oracle program with a global polynomial clock handles all encoded list sizes, charging the complete encoded input. This is finite supplied-candidate selection used in witness normalization, not an enumeration of all witnesses or refutations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 p20 normalized student verifies and combines supplied candidate witnesses; p21 Algorithm1 checks supplied witnesses and simulation outputs. Operational first-valid-candidate selection supporting the finite verification step.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_oracle_batch_choice (i : ℕ) (F : Word → Word) (hF : InFP i F) :
    ∃ G : Word → Word, InFP i G ∧ ∀ (l : List Word) (d : Word),
      G (tup [d,tup l]) = (l.filter fun w => (F w).headD false).headD d := by sorry
