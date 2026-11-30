-- Prove2me | solution 1 for etSetZMod_not_perfect
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-09T02:13:20.742043+00:00
-- url     : https://prove2.me/submissions/13d12ea5-ea0e-4653-aa93-9a9aff7b15af

-- Sol generated from Shared/SidonSetsSymmetry.lean
import Mathlib
import Definitions.hex_9c.hex_97.Def_Shared_SidonSetsCyclic
import Definitions.hex_10.hex_ec.Def_Shared_SidonSetsErdosTuran
import Definitions.hex_cf.hex_ba.Def_Shared_SidonSetsRigidity
import Theorems.hex_ea.hex_24.Thm_ErdosTuran_etSetZMod_card
import Theorems.hex_91.hex_b9.Thm_ErdosTuran_etSetZMod_isSidon
import Theorems.hex_91.hex_0f.Thm_IsSidon_perfect_iff

/-!
# Sidon sets IV: the symmetry group, and a negative result

Fourth cycle.  Cycles 1–3 produced constructions and bounds; this cycle asks the two
questions a critic would ask next.  *Which transformations preserve Sidon-ness?* and
*is the construction of cycle 3 actually optimal in its own group?*  The answers are a
symmetry group (translations and unit dilations) and a clean **negative** result: the
Erdős–Turán set, despite being Sidon in `ZMod (2p²)`, is never a perfect difference set
there.

## Main results

* `isSidon_image_add_right` — **translation invariance**: `IsSidon (A + t) ↔ IsSidon A`
  in any additive cancellative commutative monoid.
* `isSidon_image_unit_mul` — **dilation invariance**: for a unit `u` of a commutative
  ring, `IsSidon (u · A) ↔ IsSidon A`.  Together these give an affine group acting on
  the collection of Sidon sets of `ZMod N`, of order `N · φ(N)`.
* `etSetZMod_not_perfect` — **negative result**: for every odd prime `p` the reduction of
  the Erdős–Turán set modulo `2p²` is *not* a perfect difference set.  It realises
  `p² - p` of the `2p² - 1` nonzero differences, so the cyclic sandwich of cycle 3 has a
  genuine gap that no reindexing of this construction can close.

-- !-- Lab Notes -- !--
Hypothesis (Hypothesizer): (T1) Sidon-ness should be an affine-invariant notion, not an
  artefact of the chosen coordinates.  (T2) The cyclic sandwich of cycle 3 leaves a
  factor `√2`; the optimistic reading is that the Erdős–Turán set is already perfect in
  `ZMod (2p²)` and the *upper* bound is what should improve.
Experiment (Experimenter): (T1) was proved in both a monoid form (translations, using
  `add_right_cancel`) and a ring form (unit dilations, using multiplication by `u⁻¹`).
  (T2) was **refuted**: `IsSidon.perfect_iff` of cycle 2 reduces perfection to the
  cardinality equation `#A² - #A = |G| - 1`, i.e. `p² - p = 2p² - 1`, which fails for
  every `p ≥ 1` since `p² + p = 1` has no solution.  So the optimistic reading is false
  and the gap in cycle 3 is on the *construction* side.
Analysis (Analyst): this is exactly the payoff of having proved a rigidity theorem: a
  question about the geometry of a specific set ("does it hit every difference?") was
  decided by a one-line arithmetic identity.  The refutation also localises the next
  target — a perfect difference set must live in a group of order `k² - k + 1`, which
  `2p²` never is, so a genuinely different construction (Singer's) is required.
Critique (Critic): `etSetZMod_not_perfect` is a negative statement and therefore cannot
  be vacuous; it is proved by deriving a false numeric identity, not by exploiting a
  contradictory hypothesis.  The two invariance theorems are stated as `↔`, so neither
  direction is assumed.  The dilation theorem needs `u` to be a unit — for a non-unit the
  image can collapse and the statement is false.
Synthesis (PI): Sidon-ness is affine-invariant; the Erdős–Turán construction is
  provably not extremal in its own cyclic group; perfection requires order `k² - k + 1`.
-/

open Finset


variable {M : Type*} [AddCancelCommMonoid M] [DecidableEq M]



variable {R : Type*} [CommRing R] [DecidableEq R]




theorem solution{p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    haveI : NeZero (2 * p ^ 2) := ⟨by have := hp.pos; positivity⟩
    diffSet (ErdosTuran.etSetZMod p) ≠ Finset.univ.erase 0 := by
  have hp0 : 0 < p := hp.pos
  haveI : NeZero (2 * p ^ 2) := ⟨by positivity⟩
  intro hperf
  have hA : IsSidon (ErdosTuran.etSetZMod p) := ErdosTuran.etSetZMod_isSidon hp hodd
  have hcard : #(ErdosTuran.etSetZMod p) = p := ErdosTuran.etSetZMod_card hp0
  have h := hA.perfect_iff.mp hperf
  rw [hcard, ZMod.card] at h
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [sq] at h
  have hple : p ≤ p * p := Nat.le_mul_of_pos_left p hp0
  obtain ⟨q, hq⟩ : ∃ q, p * p = q := ⟨_, rfl⟩
  rw [hq] at h hple
  omega
