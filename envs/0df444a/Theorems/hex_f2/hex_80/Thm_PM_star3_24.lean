-- Prove2me | Theorems.hex_f2.hex_80.Thm_PM_star3_24
-- name    : PM.star3_24
-- status  : Proved
-- author  : @AA
-- created : 2026-10-13T16:09:50.128977+00:00
-- url     : https://prove2.me/theorems/f2801d78-914d-44cc-afb1-b9ff2237fbe0
-- title:
--   PM ✱3·24: ${\sim} (p \land {\sim} p)$
-- statement:
--   **DRAFT** — part of an in-progress public formalization of *Principia Mathematica*; it may still change, and every change is dated in the project's [change log](https://github.com/willmcginnis/principia-mathematica-lean/blob/main/docs/EXPORT_LOG.md).
--
--   **Principia Mathematica ✱3·24**: Whitehead and Russell, *Principia Mathematica*, Vol. I (1910), Part I, Section A, p. 117. PM prints (Gutenberg #78050 transcription):
--
--   $$
--   \vdash\ldotp\sim (p\ldotp\sim p)
--   $$
--
--   Formulas of PM's propositional calculus are built from propositional variables by negation ${\sim}$ and disjunction $\lor$, PM's two primitive ideas (✱1). Implication, conjunction and equivalence are PM's definitions: $p \supset q$ is ${\sim}p \lor q$ (✱1·01), $p \land q$ (PM writes $p\,.\,q$) is ${\sim}({\sim}p \lor {\sim}q)$ (✱3·01), and $p \equiv q$ is $(p \supset q) \land (q \supset p)$ (✱4·01). A *theorem of ✱1* is a formula derivable from the primitive propositions ✱1·2–✱1·6 by the rule of inference ✱1·1 (from $p$ and $p \supset q$, infer $q$).
--
--   For every formula $p$, the formula
--
--   $$
--   {\sim} (p \land {\sim} p)
--   $$
--
--   is a theorem of ✱1.
--
--   PM's Introduction lists it as the law of contradiction, among "the most important of the elementary properties of propositions appearing among the deductions".
--
--   **Formalization Note** Deep embedding of PM ✱1: formulas are the inductive type `PM.F` (variables named by strings), the theorems of ✱1 are the inductive predicate `PM.Thm`, whose constructors are ✱1·1–✱1·6, and ✱1·01, ✱3·01, ✱4·01 are reducible definitions (`F.imp`, `F.and`, `F.iff`), so PM's definitions hold by definition. The statement formula is the definition `PM.s3_24` of the bundle `PM_core_statement_formulas`. Brackets are written out in full here in place of PM's dots.
--
--   Lean/Mathlib counterpart: [`and_not_self`](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Init/SimpLemmas.lean#L259) (Lean core v4.33.1). It states the same law for Lean's own propositions, connective for connective.
--
--   Source: [`PM.t3_24` in PM/Replay.lean](https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L261-L263) at commit 2e43991fec42.
-- source:
--   Whitehead and Russell, Principia Mathematica, Vol. I (1910), ✱3·24, p. 117; formalization: https://github.com/willmcginnis/principia-mathematica-lean/blob/2e43991fec4221198853c15ba637b6c8430cec4b/PM/Replay.lean#L261-L263

import Definitions.hex_52.hex_b2.Def_PM_core_star1_system
import Definitions.hex_f7.hex_ce.Def_PM_core_statement_formulas

open PM
open F

theorem PM.star3_24 (p : F) : Thm (s3_24 p) := by sorry
