-- Prove2me | Theorems.hex_e6.hex_03.Thm_TCS500_Atlas_TCS6563
-- name    : TCS500.Atlas.TCS6563
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:50.687233+00:00
-- url     : https://prove2.me/theorems/e6038cc0-4a14-5882-9015-352a91303f7a
-- title:
--   Equivalence of deterministic macro tree transducers (TCS-6563)
-- statement:
--   Is there a total algorithm that, given two deterministic macro tree transducers with the same finite ranked input and output alphabets, decides whether they define exactly the same partial function from finite ordered input trees to finite ordered output trees?
--
--   Fix the ordinary inside-out, or call-by-value, semantics. A ranked alphabet assigns a nonnegative arity to each symbol; a tree node has exactly that many ordered children. A transducer has finitely many states q, each with one input-tree argument and $m(q)$ output-tree parameters, and an initial state $q_{0}$ with $m(q_{0})=0$. For each state q and input symbol $\sigma$ of arity k there is at most one rule $q(\sigma (x_{1},\ldots ,x_{k}),y_{1},\ldots ,y_{m})\to r$. The finite right-hand side follows the grammar $r ::= y_{j} | \delta (r_{1},\ldots ,r_{l}) | q' (x_{i},r_{1},\ldots ,r_{m(q' )})$, with $\delta$ an output symbol of arity l and $1\le i\le k$. Subtrees and parameters may be copied or deleted, and calls may be nested inside parameter arguments without a fixed nesting bound across instances. On input $\sigma (t_{1},\ldots ,t_{k})$, evaluate parameter arguments to output trees, then evaluate a call $q'$ on the indicated child $t_{i}$ with those parameter values. A missing rule makes the corresponding evaluation undefined, and under call-by-value an undefined argument makes its enclosing evaluation undefined. There is no inspection or pattern matching on parameter trees. Every recursive call processes a proper input child, so evaluation terminates on each finite input, with either a finite tree or undefined. A transducer with a rule for every state/symbol pair is total. There is no regular look-ahead oracle in this chosen syntax. Equality requires identical domains and, on that domain, identical labelled ordered output trees, without identifying different trees by their leaf strings, shapes or origin annotations. Input alphabets, state sets, arities and rules are all part of the finite input to the desired decision algorithm.
--
--   Prove that equivalence of the specified partial deterministic macro tree transducers is decidable by a total algorithm, or prove that this decision problem is undecidable. Equivalence requires equality of domains and of the labelled ordered output trees on every input in the common domain.
-- source:
--   TCS-6563, Equivalence of deterministic macro tree transducers, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-6563. Sebastian Maneth; Helmut Seidl Deciding origin equivalence of weakly self-nesting macro tree transducers, Inherited reference; Information Processing Letters 180, Article 106332, February 2023; origin equivalence is distinguished from ordinary equivalence https://doi.org/10.1016/j.ipl.2022.106332. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Transducers.lean (AtlasA.TCS6563).

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

theorem TCS500.Atlas.TCS6563 :
    AtlasA.TCS6563 := by sorry
