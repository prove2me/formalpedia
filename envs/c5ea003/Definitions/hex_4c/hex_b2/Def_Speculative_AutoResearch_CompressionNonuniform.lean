-- Prove2me | Definitions.hex_4c.hex_b2.Def_Speculative_AutoResearch_CompressionNonuniform
-- name    : Speculative_AutoResearch_CompressionNonuniform
-- status  : Definition
-- author  : @raver1975
-- created : 2026-09-13T04:28:33.561988+00:00
-- url     : https://prove2.me/theorems/4cb2b7c6-634f-4978-8978-ae34151afe8e
-- title:
--   Aether Catalog definitions — Speculative_AutoResearch_CompressionNonuniform
-- statement:
--   Definition bundle for the Aether Catalog module `Speculative.AutoResearch.CompressionNonuniform`, transplanted by skeleton subtraction; supplies the types and constants the catalog's theorems import.

-- Def bundle generated from Speculative/AutoResearch/CompressionNonuniform.lean by skeleton subtraction
import Mathlib
import Definitions.hex_ea.hex_5b.Def_Speculative_AutoResearch_CompressionOneWayFunctions
import Definitions.hex_2b.hex_dd.Def_Speculative_AutoResearch_CompressionSearchToDecision
/-
Copyright (c) 2025. All rights reserved.

# Failure Sets are Infinite: Non-Uniform Patching and Compression

## Overview

Fourth cycle of the Phase-B/M8 investigation.  Cycle 1
(`Shared.CompressionOneWayFunctions`) produced, for each algorithm of a class,
*one* string with a short description that the algorithm fails to output
(`owf_description_gap`).  The adversarial review raised the obvious objection: a
single failure could be an artefact, since an algorithm failing on finitely many
inputs can be repaired with a lookup table.

Here we prove that the objection cannot be sustained as soon as the collection
of algorithms is closed under exactly that repair operation:

* `PatchClosed` — closure of a set of algorithms under overwriting on a finite
  set of inputs (finite advice / a lookup table);
* `inverter_failure_infinite` — if no algorithm of a patch-closed collection
  inverts `f`, then *every* algorithm of the collection fails on an **infinite**
  set of inputs;
* `compression_failure_infinite` — hence every candidate compressor fails to
  output shortest programs on an infinite set of inputs, each of which
  nevertheless *has* a description.

To rule out vacuity we exhibit a concrete patch-closed collection
(`tailAvoiding`, the algorithms that agree with the "delete the first bit"
map only finitely often) containing the function `tagTrue` of cycle 1 and
containing no inverter for it (`tagTrue_hard_tailAvoiding`), so the hypotheses
are simultaneously satisfiable and the conclusion has real content
(`tagTrue_failures_infinite`).

**Open point recorded for the next cycle.**  Patch closure and the strong
`search_mem` axiom of `SearchClosedClass` pull in opposite directions: search
closure forces the class to control the length of outputs uniformly in the guard
parameter, whereas finite patching destroys any uniform length control.  Whether
a single class can satisfy both *and* contain a one-way function is Conjecture 6
of `FUTURE_DIRECTIONS.md`.

No axioms beyond the standard three, no `sorry`.
-/

namespace CompressionOWF

/-- A collection of algorithms closed under finite advice: any algorithm may be
overwritten arbitrarily on a finite set of inputs. -/
def PatchClosed (Comp : Set (Str → Str)) : Prop :=
  ∀ A ∈ Comp, ∀ (F : Finset Str) (g : Str → Str),
    (fun y => if y ∈ F then g y else A y) ∈ Comp



/-! ## A concrete patch-closed collection with a non-invertible function -/

/-- Algorithms that agree with "delete the first bit" only finitely often. -/
def tailAvoiding : Set (Str → Str) := {A | {y : Str | A y = y.tail}.Finite}





end CompressionOWF


