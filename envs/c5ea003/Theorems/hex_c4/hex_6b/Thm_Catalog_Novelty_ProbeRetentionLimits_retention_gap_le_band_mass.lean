-- Prove2me | Theorems.hex_c4.hex_6b.Thm_Catalog_Novelty_ProbeRetentionLimits_retention_gap_le_band_mass
-- name    : Catalog.Novelty.ProbeRetentionLimits.retention_gap_le_band_mass
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:16:28.151977+00:00
-- url     : https://prove2.me/theorems/c46b71f6-5731-46f4-904a-4e65fcee8cc2
-- title:
--   Boundary-band bound.
-- statement:
--   **Boundary-band bound.**  Let `μ` dominate the importance of every discarded
--   key of the rival selection `T`.  Then the entire retention loss of an
--   `ε`-accurate score is carried by the keys of `T` whose importance is within
--   `2ε` of that cut-off: the *safe core* of `T`, the keys that stand clear of the
--   boundary, is always retained.  This localises `retained_ge_of_isTopSet_sup`:
--   the relevant statistic is the mass sitting in the band, not the budget.
--
--   ```lean
--   theorem Catalog.Novelty.ProbeRetentionLimits.retention_gap_le_band_mass[DecidableEq ι] {a s : ι → ℝ} {B : ℕ}
--       {S T : Finset ι} {ε μ : ℝ} (hS : IsTopSet s B S) (hT : T.card = B)
--       (hnn : ∀ i, 0 ≤ a i) (hε : ∀ i, |a i - s i| ≤ ε) (hμ : ∀ j ∉ T, a j ≤ μ) :
--       retained a T - retained a S ≤ ∑ i ∈ T.filter (fun i => a i ≤ μ + 2 * ε), a i := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/ProbeRetentionLimits.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/ProbeRetentionLimits.lean#L409

-- Thm stub generated from Novelty/ProbeRetentionLimits.lean
import Mathlib
import Definitions.hex_a8.hex_77.Def_Novelty_AttentionRetentionKnee
import Definitions.hex_d3.hex_d3.Def_Novelty_ProbeRetentionLimits

/-!
# How much retention can a content probe buy? (NET-69, selection layer)

NET-69 runs the NET-58/61 eviction methodology on Python source instead of
prose.  Three arms select `B = 64` keys out of a context and are scored by the
**retained attention mass** of the selected set:

| arm                | retained @ B = 64 |
|--------------------|-------------------|
| accumulated-HH     | 0.9340            |
| probe-only         | 0.8149            |
| hybrid (λ = 1)     | 0.9371            |

and the linear content probe explains `R² = 0.3185` of the variance of the true
importances (prose: `0.329`).  The verdict advertised for the round is
*CONTENT-WEAKNESS-IS-DOMAIN-UNIVERSAL*.

This file is the **selection-theoretic layer** of that verdict.  A key insight
of the round — that a *low* `R²` is what makes the probe arm lose — is a claim
about the map

  `prediction accuracy  ↦  retained mass`,

and that map is exactly what can be analysed rigorously.  We fix a finite index
type of keys, true importances `a : ι → ℝ`, a score `s : ι → ℝ`, and define a
**top set** `IsTopSet s B S`: a set of `B` keys none of which is scored below a
discarded key.  This is the (possibly non-unique) output of a greedy budget-`B`
evictor driven by `s`.

The results:

* `sum_le_sum_of_isTopSet` — a top set maximises the *score* mass among all
  budget-`B` sets.  Everything else is a perturbation of this.
* `retained_le_of_isTopSet_true` — with `s = a` one recovers the oracle bound:
  no budget-`B` policy beats the top-`B` true set (`P2`, second clause, in its
  provable form).
* `retained_ge_of_isTopSet_sup` and `retained_ge_of_isTopSet_l2` — the two
  **transfer theorems**: a score whose error is small in `L∞` (resp. `L²`)
  retains almost as much as *any* competing budget-`B` set, with explicit
  losses `2Bε` and `2√(B · SSE)`.
* `retention_gap_le_of_Rsq` — the transfer theorem stated in the currency of the
  experiment: the loss of an `R²`-accurate probe against any rival arm is at
  most `2√(B (1 - R²) · SS_tot)`.
* `net69_dispersion_lower_bound` — read backwards, the *measured* 11.91-point
  loss of the probe arm at `B = 64, R² = 0.3185` is a **lower bound on the
  dispersion of the true importances**: `SS_tot > 8 · 10⁻⁵`.  A measurement of
  the probe deficit is therefore also a measurement of the key population; the
  two numbers are not independent.
* `bound_ratio_code_prose_lt_one_percent` — the code and prose `R²` values
  (`0.3185` vs `0.329`) give worst-case losses within `0.8 %` of each other.
  This is the *quantitative content* of "domain-universal": the two rounds are
  not merely qualitatively similar, they are numerically indistinguishable at
  the level of the guarantee.
* `exists_probe_perfect_retention_with_Rsq` — the **critical** result.  For
  *every* target `R² = ρ ∈ (0,1)` there is a probe with exactly that `R²` that
  reproduces the oracle set for *every* budget.  Hence `R² = 0.32` by itself
  cannot explain the 12-point loss: the loss is caused by the *direction* of
  the residual, never by its size alone.  The bound above is one-sided, and
  provably so.
-/

open Catalog.Novelty.ProbeRetentionLimits

open Finset

variable {ι : Type*} [Fintype ι]

/-! ### 1. Budget-`B` selection and top sets -/








/-! ### 2. The two transfer theorems -/








/-! ### 3. `R²` and the measured NET-69 numbers -/









/-! ### 4. `R²` cannot be the mechanism -/






/-! ### 5. The boundary band: where the loss actually lives -/

omit [Fintype ι] in
open Classical in

theorem Catalog.Novelty.ProbeRetentionLimits.retention_gap_le_band_mass[DecidableEq ι] {a s : ι → ℝ} {B : ℕ}
    {S T : Finset ι} {ε μ : ℝ} (hS : IsTopSet s B S) (hT : T.card = B)
    (hnn : ∀ i, 0 ≤ a i) (hε : ∀ i, |a i - s i| ≤ ε) (hμ : ∀ j ∉ T, a j ≤ μ) :
    retained a T - retained a S ≤ ∑ i ∈ T.filter (fun i => a i ≤ μ + 2 * ε), a i := by sorry
