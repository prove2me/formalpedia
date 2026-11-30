-- Prove2me | Theorems.hex_2d.hex_52.Thm_Catalog_Novelty_KneeDilutionGrid_collisionMass_tokenSplit_le
-- name    : Catalog.Novelty.KneeDilutionGrid.collisionMass_tokenSplit_le
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:11:20.650748+00:00
-- url     : https://prove2.me/theorems/2d524e1d-d72c-4a57-8a84-3f836962448c
-- title:
--   A collision bound `C` for the profile gives the bound `C / r` for its
-- statement:
--   A collision bound `C` for the profile gives the bound `C / r` for its
--   `r`-fold dilution, at every budget.
--
--   ```lean
--   theorem Catalog.Novelty.KneeDilutionGrid.collisionMass_tokenSplit_le{r : ℕ} (hr : 0 < r) {p : ℕ → ℝ} {C : ℝ}
--       (hbound : ∀ k, collisionMass p k ≤ C) (k : ℕ) :
--       collisionMass (tokenSplit r p) k ≤ C / r := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/KneeCollisionBound.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/KneeCollisionBound.lean#L86

-- Thm stub generated from Novelty/KneeCollisionBound.lean
import Mathlib
import Definitions.hex_50.hex_ab.Def_Novelty_KneeCollisionBound
import Definitions.hex_21.hex_00.Def_Novelty_KneeDilutionGrid

/-!
# An information-theoretic lower bound for the memory knee (NET-72, round 3)

`Novelty.KneeDilutionGrid` derived the knee of a diluted profile from the
tokens-per-word ratio.  That is a *mechanistic* explanation and it needs the
tokenizer.  This file gives a **tokenizer-free** lower bound for the knee in
terms of a single scalar statistic of the attention profile, its **collision
mass** (Rényi-2 mass) `collisionMass p k = ∑_{i<k} p i ^ 2`:

* `prefixMass_sq_le_collision` — Cauchy–Schwarz: `(∑_{i<k} p i)² ≤ k · ∑_{i<k} p i²`.
* `knee_ge_of_collision` — hence if the collision mass never exceeds `C`, then
  `knee p tau ≥ tau² / C`.  Flat (high-entropy, low-collision) attention forces a
  large knee; peaked attention permits a small one.
* `collisionMass_tokenSplit` — dilution by `r` divides the collision mass by `r`
  exactly, so the entropy bound is amplified by `r`
  (`dilution_amplifies_collision_bound`): the information-theoretic route
  reproduces the multiplicative law of `dilution_law` *without* referring to the
  tokenizer.  Two independent derivations of the same scaling.
* `collision_bound_sharp` — the bound is attained by the flat profile, so no
  better function of the collision mass exists.

Read against NET-72: the French cell is predicted to have a smaller collision
mass (flatter attention) than the English cell at the same context length, and
`knee ≥ tau²/C` then puts the knee beyond the arithmetic grid.  The bound is
measurable from attention maps alone, which makes it a falsifiable successor to
the tokens-per-word hypothesis.
-/

open Catalog.Novelty.KneeDilutionGrid

open Finset

theorem Catalog.Novelty.KneeDilutionGrid.collisionMass_tokenSplit_le{r : ℕ} (hr : 0 < r) {p : ℕ → ℝ} {C : ℝ}
    (hbound : ∀ k, collisionMass p k ≤ C) (k : ℕ) :
    collisionMass (tokenSplit r p) k ≤ C / r := by sorry
