-- Prove2me | solution 1 for DestructiveVerification.transcript_eventually_periodic
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T22:44:56.519876+00:00
-- url     : https://prove2.me/submissions/f9d4ca6e-6b71-41fc-996d-d248c447841d

-- Sol generated from Combinatorics/DestructiveVerificationRealization.lean
import Mathlib
import Definitions.hex_b0.hex_16.Def_Combinatorics_DestructiveVerification
import Definitions.hex_76.hex_13.Def_Combinatorics_DestructiveVerificationDepth
import Definitions.hex_44.hex_c9.Def_Combinatorics_DestructiveVerificationRealization
import Theorems.hex_48.hex_fa.Thm_DestructiveVerification_exists_orbit_recurrence
import Theorems.hex_29.hex_70.Thm_DestructiveVerification_iterate_period_of_recurrence
/-
# Destructive verification III: which verdict streams are realisable?

`Combinatorics.DestructiveVerificationDepth` shows that re-running a test on its
own residue produces a verdict stream — the *transcript* — that a finite dish
space cannot make arbitrarily wild.  This file pins down **exactly** which
streams occur.

Main results.

* `DestructiveVerification.transcript_eventually_periodic` — on `n` dishes every
  transcript is eventually periodic with preperiod `i` and period `p`
  satisfying `i + p ≤ n`.  (Analysis side.)
* `DestructiveVerification.transcript_realization` — conversely, *every*
  eventually periodic Boolean stream with preperiod `i` and period `p` is the
  transcript of an explicit test on exactly `i + p` dishes, the **rho test**
  whose residue map is the classical "rho" shape: a tail of length `i` feeding a
  cycle of length `p`.  (Synthesis side.)
* `DestructiveVerification.transcript_characterization` — the two combine into
  an exact characterisation: a stream is the transcript of a test on at most `n`
  dishes **iff** it is eventually periodic with `preperiod + period ≤ n`.  This
  is a state-complexity duality for destructive verification: the number of
  dishes needed to realise a verification behaviour is exactly the combinatorial
  complexity `i + p` of its verdict stream.
* `DestructiveVerification.nondestructive_transcript_iff` — the certificates sit
  exactly at the bottom of this scale: a test is nondestructive-like on a dish
  (constant transcript) iff its stream has period `1` and preperiod `0`, i.e.
  `i + p = 1`, the minimum possible.
* `DestructiveVerification.exists_test_of_state_complexity` — a strictness
  corollary: for each `n` there is a stream realisable on `n` dishes but on no
  fewer, so the dish-count hierarchy of verification behaviours is strict at
  every level.

Everything is proved from the orbit lemma of the previous file plus an explicit
combinatorial construction; no hardness assumption of any kind is used.
-/

open DestructiveVerification

variable {D : Type*}

/-! ## 1. Analysis: transcripts on `n` dishes are eventually periodic -/



/-! ## 2. Synthesis: the rho test -/


variable (i p : ℕ)




variable {i p}








/-! ## 3. The characterisation -/






open DestructiveVerification in
theorem solution[Fintype D] (t : Test D) (d : D) :
    ∃ i p, 0 < p ∧ i + p ≤ Fintype.card D ∧
      ∀ m, i ≤ m → transcript t d (m + p) = transcript t d m := by
  obtain ⟨i, p, hp, hip, hper⟩ := exists_orbit_recurrence (residue t) d
  refine ⟨i, p, hp, hip, fun m hm => ?_⟩
  simp only [transcript]
  rw [iterate_period_of_recurrence hper m hm]
