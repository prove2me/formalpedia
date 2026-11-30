-- Prove2me | Theorems.hex_a1.hex_fe.Thm_ExternalInterpretationGalois_mem_iff_preserves_recoverable
-- name    : ExternalInterpretationGalois.mem_iff_preserves_recoverable
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T01:51:07.419712+00:00
-- url     : https://prove2.me/theorems/a1fe74ae-6732-4a45-a17d-4e0ff5e2d92a
-- title:
--   Krasner-style closure theorem.
-- statement:
--   **Krasner-style closure theorem.**  A permutation belongs to the symmetry
--   group exactly when it preserves every interpretation that this group makes
--   recoverable.  Thus the group is reconstructible from its recoverable theory.
--
--   ```lean
--   theorem ExternalInterpretationGalois.mem_iff_preserves_recoverable{G : Subgroup (Equiv.Perm α)}
--       {σ : Equiv.Perm α} :
--       σ ∈ G ↔ ∀ I ∈ invTheory G, Preserves σ I := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Applications/ExternalInterpretationGalois.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Applications/ExternalInterpretationGalois.lean#L146

-- Thm stub generated from Applications/ExternalInterpretationGalois.lean
import Mathlib
import Definitions.hex_19.hex_e5.Def_Applications_ExternalInterpretationDefinability
import Definitions.hex_52.hex_ca.Def_Applications_ExternalInterpretationGalois
/-
# A Galois Correspondence Between Symmetry Groups and Interpretation Theories

The companion files show that an external interpretation `I : M → V` descends to
structural truth exactly when it is constant on the orbits of the symmetry group
`G` (`ExternalInterpretationDefinability.recoverable_iff_orbitConstant`).  That
result takes the group as given.  This file asks the *inverse* question:

> How much of the symmetry group is visible in the collection of interpretations
> it makes recoverable?

The answer is: **all of it**, provided the interpretations are allowed to speak
about *configurations* (tuples of elements) rather than single points.  Writing
`Config α = α → α` for the space of `α`-indexed configurations, with a
permutation acting pointwise on values, we prove

* `mem_iff_preserves_recoverable` — a permutation `σ` lies in `G` **iff** it
  preserves every `G`-recoverable interpretation of configurations.  This is a
  Krasner-style closure theorem for permutation groups: no proper overgroup and
  no proper subgroup can have the same recoverable theory.
* `invTheory_injective` — hence `G ↦ (its recoverable theory)` is injective, so
  the lattice of symmetry groups embeds into the lattice of interpretation
  theories, antitonically (`invTheory_antitone`, `symGroup_antitone`).
* `symGroup_invTheory` / `invTheory_symGroup_invTheory` — the pair
  (`symGroup`, `invTheory`) is a Galois connection whose group-side closure
  operator is the identity: symmetry groups are exactly the Galois-closed
  objects.
* `invTheory_lt_of_lt` — strict inclusions of groups give strict inclusions of
  theories, and `bool_theories_ne` is a concrete two-element witness.

The moral for the definability programme: "structural truth" determines its own
symmetry group, so the recoverability boundary studied in the other files is an
intrinsic invariant of the theory, not an artefact of the chosen group
presentation.
-/


open ExternalInterpretationGalois

open ExternalInterpretationDefinability

universe u

variable {α : Type u}

/-! ## Configurations and the pointwise action -/






/-! ## The two sides of the correspondence -/






/-! ## Recoverable interpretations of configurations -/

theorem ExternalInterpretationGalois.mem_iff_preserves_recoverable{G : Subgroup (Equiv.Perm α)}
    {σ : Equiv.Perm α} :
    σ ∈ G ↔ ∀ I ∈ invTheory G, Preserves σ I := by sorry
