-- Prove2me | Theorems.hex_e5.hex_39.Thm_Catalog_Novelty_KneeDilutionGrid_accuracy_knee_decoupling
-- name    : Catalog.Novelty.KneeDilutionGrid.accuracy_knee_decoupling
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T15:11:14.99887+00:00
-- url     : https://prove2.me/theorems/e539ada7-de0a-4748-b384-3508fa229b09
-- title:
--   Accuracy/knee decoupling, with both signs.
-- statement:
--   **Accuracy/knee decoupling, with both signs.**  There are four cells with
--   only two accuracy values `0 < 1` such that in one pair the higher accuracy comes
--   with the *larger* knee and in the other pair with the *smaller* knee.  Hence no
--   function (in particular no monotone one) sends full-context accuracy to the
--   memory knee: "code is easier and cheaper" and "French is easier and dearer" are
--   both realisable.
--
--   ```lean
--   theorem Catalog.Novelty.KneeDilutionGrid.accuracy_knee_decoupling:
--       ∃ D1 D2 D3 D4 : DomainCell,
--         D1.acc = D3.acc ∧ D2.acc = D4.acc ∧ D1.acc < D2.acc ∧
--         D1.knee 1 < D2.knee 1 ∧ D4.knee 1 < D3.knee 1 := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Novelty/KneeDilutionGrid.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Novelty/KneeDilutionGrid.lean#L508

-- Thm stub generated from Novelty/KneeDilutionGrid.lean
import Mathlib
import Definitions.hex_21.hex_00.Def_Novelty_KneeDilutionGrid

/-!
# The knee of an attention budget: grids, dilution, and the French anomaly (NET-72)

This file formalises the structural content of the NET-72 measurement
**THE-FRENCH-KNEE-EXCEEDS-THE-GRID**.

The empirical situation: a limited-memory (top-`k` key retention) sweep over the
budget grid `{…, 24}` at context 512 and `{…, 32}` at context 1024 found that on
French prose *no* grid point reached the retention bar (`0.9648` and `0.9680`
retained at the best grid point).  On English prose, code and mathematics the
knee had always been inside the grid, and the observed domain shifts were small
(`±4` keys — "one fine-step").  French broke the bracket.

We prove five things about the underlying mathematics, using an **attention
profile** `p : ℕ → ℝ` (the attention mass carried by the `i`-th most important
key, so `p` is nonnegative and antitone), its prefix mass `prefixMass p k`
(the mass retained by a budget of `k` keys), and the **knee**
`knee p tau = sInf {k | tau ≤ prefixMass p k}` (the least budget meeting the bar).

* `knee_exceeds_grid`, `knee_exceeds_grid_max`, `net72_french_knee_beyond_grid` —
  the honest reading of a failed sweep: if every grid point falls below the bar
  then the knee is *strictly larger than every grid point*.  A grid can only ever
  certify a **lower** bound on the knee.
* `grid_underdetermines_knee` — and that lower bound is all one gets: for every
  target `N` beyond the grid there is a profile with *exactly the same retention
  at every grid point*, and knee exactly `N`.  So "knee > 32" is not evidence for
  "knee = 36"; the size of the excess is invisible to the sweep.
* `dilution_law` — the tokenisation mechanism, exactly.  If a domain shift splits
  every semantic unit into `r` tokens of equal share (mass-preserving dilution
  `tokenSplit`), then the knee scales *multiplicatively*:
  `r * (knee p tau - 1) < knee (tokenSplit r p) tau ≤ r * knee p tau`.
  Both ends are attained (`dilution_upper_sharp`, `dilution_lower_sharp`), so the
  sandwich cannot be tightened.
* `no_additive_domain_shift_law` — the refutation of the "±4 fine-step" law:
  for **every** offset `d` there is a profile and a tokens-per-word ratio for
  which the knee jumps by more than `d`.  A multiplicative law admits no uniform
  additive bracket, which is precisely why French escaped the grid.
* `accuracy_knee_decoupling` — full-context accuracy and the knee are logically
  independent: two domains with the *same* accuracies can have the knee ordering
  in either direction ("code: easier and cheaper", "French: easier and dearer").

All constants are explicit; nothing is asymptotic.
-/

open Catalog.Novelty.KneeDilutionGrid

open Finset

/-! ### 1. Profiles, retained mass, and the knee -/












/-! ### 2. A failed grid sweep bounds the knee only from below -/




/-! ### 3. Flat and two-level profiles (the calibration objects) -/











/-! ### 4. A grid reading determines nothing above the grid -/







/-! ### 5. The tokenisation mechanism: mass-preserving dilution -/











/-! ### 6. Sharpness of the dilution law -/




/-! ### 7. No additive domain-shift law -/


/-! ### 8. Accuracy and knee are logically independent -/

theorem Catalog.Novelty.KneeDilutionGrid.accuracy_knee_decoupling:
    ∃ D1 D2 D3 D4 : DomainCell,
      D1.acc = D3.acc ∧ D2.acc = D4.acc ∧ D1.acc < D2.acc ∧
      D1.knee 1 < D2.knee 1 ∧ D4.knee 1 < D3.knee 1 := by sorry
