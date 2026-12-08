-- Prove2me | Theorems.hex_f1.hex_10.Thm_TCS500_Atlas_TCS7437
-- name    : TCS500.Atlas.TCS7437
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:23.303159+00:00
-- url     : https://prove2.me/theorems/f110c8d1-9dc4-5ce8-8227-3fca9fe8b106
-- title:
--   Polynomial-time query outside DynFO (TCS-7437)
-- statement:
--   Editorial uniform-initialization variant: is there an isomorphism-invariant polynomial-time Boolean query on some fixed finite relational vocabulary that is not maintainable by any first-order dynamic program with built-in order, addition and multiplication and first-order initialization from the empty input?
--
--   For each n≥1 the domain is {0,…,n−1}. The fixed input vocabulary contains finitely many relation symbols of fixed arities; initially each input relation is empty. One update inserts or deletes a single tuple in one relation. Redundant insertion and deletion are allowed. A Boolean query assigns a truth value to every finite nonempty input structure and is unchanged by renaming domain elements. Polynomial time means a uniform deterministic Turing algorithm on explicit relation-table encodings.
--
--   A dynamic program has a finite auxiliary relational vocabulary, with any fixed finite arities and a designated zero-ary answer relation. The built-ins are order < and ternary Add and Mult, where Add(a,b,c) means a+b=c<n and Mult(a,b,c) means ab=c<n, using ordinary nonmodular arithmetic. For every input relation and update kind, one first-order formula for each auxiliary symbol defines its new tuples from the old state and the changed tuple. Evaluation is simultaneous; quantifiers range over the unchanged finite domain. There are no auxiliary functions.
--
--   Initial auxiliary relations are defined by fixed first-order formulas using only equality and the built-ins. The formulas are uniform in n and histories. The answer must be correct initially and after every update prefix. The question asks for one query outside this class, not a family requiring progressively larger arity. This precisely selects FO initialization; it does not ask for separation against arbitrary noncomputable advice in the initial state.
--
--   Provide a concrete polynomial-time query with a complete Lean-checked proof that no program in this model maintains it, or prove every polynomial-time query has such a program. A lower bound only against bounded auxiliary arity or quantifier-free updates is insufficient.
-- source:
--   TCS-7437, Polynomial-time query outside DynFO, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7437. Thomas Schwentick An Open Question in Dynamic Descriptive Complexity, Slides 5–7; the FO-initialization convention is specified editorially here. https://databasetheory.org/sites/default/files/blog_attach/SchwentickOpenProblems_0.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/DynLogic.lean (TCS500.Full.D.dynFO).

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

theorem TCS500.Atlas.TCS7437 :
    TCS500.Full.D.dynFO := by sorry
