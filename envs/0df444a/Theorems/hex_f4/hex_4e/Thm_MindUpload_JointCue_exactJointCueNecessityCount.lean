-- Prove2me | Theorems.hex_f4.hex_4e.Thm_MindUpload_JointCue_exactJointCueNecessityCount
-- name    : MindUpload.JointCue.exactJointCueNecessityCount
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T02:33:30.54618+00:00
-- url     : https://prove2.me/theorems/f44ebff3-d552-5af9-9483-2b1f2d423bb1
-- title:
--   Sharp count of states requiring both cues from pooled recall totals
-- statement:
--   In a synthetic memory assay, the same $N$ starting states are run from reset under four conditions: no cue, cue A, cue B, and both cues. Each run produces a binary recall score. Assume monotone responses per state: adding a cue cannot change that state's success into failure. Let the four retained success counts be $S,A,B,C$ respectively; the per-state linkage between conditions was not retained. A state requires the pair if it fails with cue A alone and with cue B alone, but succeeds with both. Its no-cue outcome is then a failure by monotonicity.
--
--   Prove that an integer total $T\ge0$ of pair-requiring states is realizable exactly when
--   $$
--   C\le N,\qquad S+C\le A+B+T,\qquad T+A\le C,\qquad T+B\le C.
--   $$
--   Equivalently, when $C\le N$, the feasible counts lie between $\max(0,S+C-A-B)$ and $\min(C-A,C-B)$, with no feasible count if this interval is empty. In Lean a row gives the no-cue, A-only, B-only and both-cue outcomes in that order. This is an exact finite check on what pooled recall scores can reveal about requiring both cues. It does not establish monotonicity in real participants, infer individual causal effects across unrelated cohorts, or describe the game's actual experiment.
-- source:
--   https://mind-upload.com/projects/engram/

import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Count

namespace MindUpload.JointCue

abbrev Outcome := Bool × Bool × Bool × Bool

def allowed (v : Outcome) : Bool :=
  let (o,a,b,c) := v
  (!o || a) && (!o || b) && (!a || c) && (!b || c)

def onlyBoth (v : Outcome) : Bool :=
  let (_,a,b,c) := v
  !a && !b && c

def baseCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.1)
def cueACount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.1)
def cueBCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.2.1)
def bothCount (xs : List Outcome) : ℕ := xs.countP (fun v => v.2.2.2)
def needBothCount (xs : List Outcome) : ℕ := xs.countP onlyBoth

theorem exactJointCueNecessityCount (N S A B C T : ℕ) :
    (∃ xs : List Outcome, xs.length = N ∧ (∀ v ∈ xs, allowed v = true) ∧
      baseCount xs = S ∧ cueACount xs = A ∧ cueBCount xs = B ∧
      bothCount xs = C ∧ needBothCount xs = T) ↔
    C ≤ N ∧ S+C ≤ A+B+T ∧ T+A ≤ C ∧ T+B ≤ C := by sorry

end MindUpload.JointCue
