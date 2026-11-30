-- Prove2me | Theorems.hex_d1.hex_e8.Thm_Catalog_Novelty_SidonMultiKernel_sidon_iff_diff_card
-- name    : Catalog.Novelty.SidonMultiKernel.sidon_iff_diff_card
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:16:52.506863+00:00
-- url     : https://prove2.me/theorems/d1e835f6-5d89-4f9f-90cb-d515338f2e62
-- title:
--   Main Theorem 2.
-- statement:
--   **Main Theorem 2.**  A nonempty finite set of integers is Sidon **iff** its
--   difference set has the maximal possible cardinality `|s - s| + |s| = |s|² + 1`.
--   The maximal-difference-set property is thus an exact characterisation of the
--   Sidon condition.
--
--   ```lean
--   theorem Catalog.Novelty.SidonMultiKernel.sidon_iff_diff_card(s : Finset ℤ) (hne : s.Nonempty) :
--       IsSidon s ↔ (s - s).card + s.card = s.card ^ 2 + 1 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/DifferenceKernel.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/DifferenceKernel.lean#L157

-- Thm stub generated from Novelty/DifferenceKernel.lean
import Mathlib
import Definitions.hex_71.hex_e8.Def_Novelty_DifferenceKernel
/-
Copyright (c) 2025 Harmonic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Sidon sets: the difference kernel, its exact cardinality, and a sharp characterisation

A finite set of integers `s` is a **Sidon set** (a `B₂` set) when all of its
pairwise sums are distinct.  Companion catalog work analyses the *sum* kernel
`r⁺_s = 1_s * 1_s` (representation function, additive energy, sumset size).
This file develops the complementary **difference kernel** `r⁻_s(x) = #{(a,b) ∈
s² : a - b = x}`, i.e. the correlation `1_s ⋆ 1_s`.

The two convolution kernels `r⁺` and `r⁻` are the "multi-kernel" pair whose
combined support governs the additive structure of `s`.  For a Sidon set the
difference kernel is as *spread out* as possible: every nonzero difference is
attained exactly once, so the difference set `s - s` attains the maximal
possible cardinality `|s|² - |s| + 1` (the `|s|²-|s|` ordered pairs of distinct
elements, all distinct, together with `0`).  Conversely, attaining this maximum
*characterises* Sidon sets.

## Main results

* `sidon_diff_card` — for a nonempty Sidon set, `|s - s| + |s| = |s|² + 1`,
  i.e. `|s - s| = |s|² - |s| + 1`.
* `sidon_iff_diff_card` — a nonempty set is Sidon **iff** its difference set has
  the maximal cardinality `|s - s| + |s| = |s|² + 1`.

## Tags
Sidon set, B₂ set, difference set, correlation kernel, additive combinatorics

-- !-- Lab Notes -- !--
**Hypothesis (Hypothesizer).**  The classical Sidon theory pins down the *sum*
side: for a Sidon set `2|s+s| = |s|(|s|+1)`.  We conjectured a dual statement
for the *difference* kernel: since a Sidon set has all pairwise differences
distinct, the difference set should have the maximal cardinality
`|s-s| = |s|²-|s|+1`, and — more strongly — this maximum should *characterise*
Sidon sets.

**Experiment (Experimenter).**  Direct computation on the power-of-two Sidon set
`{1,2,4,8}` (|s|=4): `|s+s| = 10`, `|s-s| = 13 = 16-4+1` ✓, while the
non-Sidon `{1,2,3,4}` gives `|s-s| = 7 < 13`.  The extremal gap confirmed the
"maximal difference set ⇔ Sidon" hypothesis.

**Analysis (Analyst).**  The whole phenomenon factors through a single
equivalence, `sidon_iff_diffMap_injOn`: `s` is Sidon iff the map `(a,b)↦a-b` is
injective on the off-diagonal.  From there the counts are pure `Finset`
bookkeeping (`card_image_of_injOn`, `offDiag_card`, `card_insert_of_notMem`).
Injectivity failed on the *whole* square (the diagonal always collapses to `0`),
which is why the statements are phrased on `offDiag` and `s` must be nonempty
(the empty set is vacuously Sidon but has `|s-s| = 0 ≠ 1`).

**Critique (Critic).**  Neither theorem is vacuous: the reverse direction of
`sidon_iff_diff_card` genuinely recovers the Sidon property from a cardinality
equation, and the proofs use `card_image_iff`, `offDiag_card` and `omega`, not
`decide`/`native_decide`.  The nonemptiness hypothesis is load-bearing and
minimal.

**Synthesis (PI).**  The difference kernel yields an exact cardinality *and* a
new characterisation, dual to the known sum-kernel results, and feeds the
sum/difference "multi-kernel" identity in `MultiKernelLaw.lean`.
-- !-- Lab Notes -- !--
-/

open Finset
open scoped Pointwise

open Catalog.Novelty.SidonMultiKernel

theorem Catalog.Novelty.SidonMultiKernel.sidon_iff_diff_card(s : Finset ℤ) (hne : s.Nonempty) :
    IsSidon s ↔ (s - s).card + s.card = s.card ^ 2 + 1 := by sorry
