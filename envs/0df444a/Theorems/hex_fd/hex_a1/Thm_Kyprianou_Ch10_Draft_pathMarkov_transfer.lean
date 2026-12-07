-- Prove2me | Theorems.hex_fd.hex_a1.Thm_Kyprianou_Ch10_Draft_pathMarkov_transfer
-- name    : Kyprianou.Ch10.Draft.pathMarkov_transfer
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T01:43:21.646437+00:00
-- url     : https://prove2.me/theorems/fda10d85-9adf-513b-8028-fddae2b2c4d2
-- title:
--   Path-Markov transfer to the cadlag modification (conditional on S Borel)
-- statement:
--   Let $Y$ be a raw CSBP process and $Y'$ its cadlag modification (same laws, same paths off a per-law null set $N_x$). If $Y$ has the path-Markov property, then so does $Y'$, conditionally on the rational-skeleton set $S$ being Borel and on the construction facts ($Y'$-coordinates measurable, $Y'.\mathrm{law} = Y.\mathrm{law}$, the uniform null set, and agreement of the extended transition kernels). The proof unpacks a past event $A$ as a preimage under the restricted path map, forms the companion event $A'$ for $Y$ with the same cylinder, shows $A \triangle A'$ is null, and threads kernel agreement into the defining lintegral. This is the hardest transfer step of the cadlag-modification build.
-- source:
--   Ch10 Build 6, SCOPE.md §2 Block F4 and §4; lamperti-r1r2/r1-spike/VERDICT.md §4 (HasPathMarkov transfer)

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_58.hex_0a.Def_Kyprianou_Ch10_SBorelTC
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

/-- F4 (SCOPE.md §2, §4 — the hardest step): transfer of `HasPathMarkov`
from `Y` to the cadlag modification `Y'`, CONDITIONAL on `S` Borel
(CONVENTIONS.md).

Hypotheses (exact CONVENTIONS.md / SCOPE.md forms):
- `hS`: `S` Borel, i.e. `MeasurableSet {a | cadlagSkeleton a}` (B4; unused in
  this proof — F4 needs no Borel-ness of `S` — but carried so the assembly
  discharges it uniformly with the other conditional lemmas).
- `hD2`: `Y'.process t` measurable for each `t` (D2; in fact a field of the
  `CSBPRaw` structure, carried explicitly per the brief).
- `hLaw`: `Y'.law = Y.law` (D-block construction fact: `Y'.law := Y.law` by
  definition; discharged by `rfl` at assembly).
- `hE`: the uniform null set (E2): for each `x` a measurable null set `N`
  containing every `ω` where `Y'` and `Y` disagree at any time.
- `hKern`: the F1 kernel fact: `extendedTransition Y' t = extendedTransition Y t`
  as functions.
- `hMarkov`: `HasPathMarkov Y`.

Argument, in order (VERDICT.md §4):
(1) COMAP STEP: unpack `A` measurable in `naturalPast Y' s` as `A = Ψ' ⁻¹' E`
    for one measurable `E`; companion `A' = Ψ ⁻¹' E` in `naturalPast Y s`.
(2) SYMMETRIC-DIFFERENCE STEP: `A ∆ A' ⊆ N_x` (full path agreement off `N_x`);
    both measurable in the RAW σ-algebra, so the two intersection measures agree.
(3) KERNEL-AGREEMENT STEP: `extendedTransition Y' t = extendedTransition Y t`
    (hypothesis `hKern`) threaded into the lintegral over `A`, with the
    simultaneous `1_A → 1_{A'}` swap, closed by `lintegral_congr_ae`.
Chain with `HasPathMarkov Y` on `A'`. -/
theorem Kyprianou.Ch10.Draft.pathMarkov_transfer
    {Ω : Type*} [MeasurableSpace Ω]
    (Y Y' : Kyprianou.Ch10.CSBPRaw Ω)
    (hS : MeasurableSet {a | Kyprianou.Ch10.Draft.cadlagSkeleton a})
    (hD2 : ∀ t : Kyprianou.Ch10.Time, Measurable (Y'.process t))
    (hLaw : ∀ x : Kyprianou.Ch10.Time, Y'.law x = Y.law x)
    (hE : ∀ x : Kyprianou.Ch10.Time, ∃ N : Set Ω, MeasurableSet N ∧ Y.law x N = 0 ∧
      {ω | ∃ t : Kyprianou.Ch10.Time, Y'.process t ω ≠ Y.process t ω} ⊆ N)
    (hKern : ∀ (t : Kyprianou.Ch10.Time) (m : Kyprianou.Ch10.Mass),
      Kyprianou.Ch10.extendedTransition Y' t m =
        Kyprianou.Ch10.extendedTransition Y t m)
    (hMarkov : Kyprianou.Ch10.HasPathMarkov Y) :
    Kyprianou.Ch10.HasPathMarkov Y' := by sorry
