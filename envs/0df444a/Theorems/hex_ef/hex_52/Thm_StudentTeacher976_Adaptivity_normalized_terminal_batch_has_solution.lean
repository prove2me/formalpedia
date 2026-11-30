-- Prove2me | Theorems.hex_ef.hex_52.Thm_StudentTeacher976_Adaptivity_normalized_terminal_batch_has_solution
-- name    : StudentTeacher976.Adaptivity.normalized_terminal_batch_has_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:52.075837+00:00
-- url     : https://prove2.me/theorems/ef52fc34-beae-4aba-bbdc-a65a4d0cc3b6
-- title:
--   A terminal normalized batch contains a fully correct witness tuple
-- statement:
--   Let $W$ be a witness presentation, $X$ an input tuple, and $f(X,t,H)$ the current raw candidate batch at any round $t$ with any preceding reply history $H$. Assume this batch is nonempty and each candidate has exactly one coordinate per input, with the prescribed exact witness length at every coordinate. Normalize using the source's actual rule: at each coordinate, select the first valid witness among earlier replies and all current candidates, retaining the original entry if none is available.
--
--   If the fixed teacher is terminal on this normalized batch, then some candidate in that same batch is a valid solution of the whole witness-tuple relation:
--
--   $$
--   \exists Y\in\operatorname{Norm}_{W}(f)(X,t,H),\qquad
--   \forall j<|X|,\quad
--   \operatorname{Positive}_{W}(X_j)\Longrightarrow\operatorname{Valid}_{W}(X_j,Y_j).
--   $$
--
--   The candidate also has the required tuple length and exact witness lengths. The input words may have different lengths. No winning, uniformity, hardness or fixed-point assumption is used; nonemptiness is explicit.
--
--   This formalizes the source's observation on p.20 that, when no uncovered positive coordinate remains, the student can combine the available witnesses into a correct tuple. Coordinate coverage and fully correct candidates are related here by the specified normalization operation, with no change to the number of candidates.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p20 normalization and fixed-teacher paragraphs before Claim3.1: if there is no uncovered positive index the student can output the tuple of all correct witnesses. Stage-level correctness of the published normalization, used at p21 Algorithm1 terminal simulation.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.normalized_terminal_batch_has_solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hne : ∃ Y, Y ∈ f X t H)
    (hshape : ∀ Y ∈ f X t H, Y.length=X.length ∧
      ∀ j < X.length, (Y.getD j []).length=W.length.eval (X.getD j []).length)
    (hterm : teacher W X (normalize W f X t H)=none) :
    ∃ Y ∈ normalize W f X t H, TupleRelation W X Y := by sorry
