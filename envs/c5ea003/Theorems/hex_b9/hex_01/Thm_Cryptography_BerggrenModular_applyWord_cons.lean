-- Prove2me | Theorems.hex_b9.hex_01.Thm_Cryptography_BerggrenModular_applyWord_cons
-- name    : Cryptography.BerggrenModular.applyWord_cons
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-12T02:37:58.521296+00:00
-- url     : https://prove2.me/theorems/b901c521-ff39-4884-90e8-beb18d28c45a
-- title:
--   ApplyWord cons
-- statement:
--   Formal statement of `Cryptography.BerggrenModular.applyWord_cons` from the Aether Catalog (Cryptography). The mathematical content is given by the Lean statement below; a human-readable write-up is pending.
--
--   ```lean
--   theorem Cryptography.BerggrenModular.applyWord_cons(i : Move) (w : List Move) (v : Tri) :
--       applyWord (i :: w) v = applyMove i (applyWord w v) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Cryptography/BerggrenModular/Core.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Cryptography/BerggrenModular/Core.lean#L166

-- Thm stub generated from Cryptography/BerggrenModular/Core.lean
import Mathlib
import Definitions.hex_52.hex_b3.Def_Cryptography_BerggrenModular_Core

/-!
# Berggren moves over `ℤ`: the exact move classifier and free-monoid seed recovery

This file is the integer-side foundation for the modular study carried out in
`Cryptography.BerggrenModular.Modular` and
`Cryptography.BerggrenModular.Hardness`.

The three Berggren (Barning–Hall) moves `B₁, B₂, B₃` act on integer triples and
preserve the Lorentz form `a² + b² − c²`; on the cone of positive Pythagorean
triples they generate a ternary tree rooted at `(3,4,5)`.

The central object here is an **exact, purely linear classifier**

```
whichMove (a,b,c) = if 5a < 3c then B₁ else if 5a < 4c then B₂ else B₃
```

which reads off, from a single child state, *which* move produced it.  The
thresholds `3/5` and `4/5` are the images of the ratio tests `m < 2n`,
`2n < m < 3n`, `m > 3n` in the Euclid parametrisation `a = m²−n²`, `b = 2mn`,
`c = m²+n²`, transported through `m/n = √((c+a)/(c−a))`.

## Main results

* `whichMove_applyMove` — soundness *and* completeness of the classifier over `ℤ`.
* `applyMove_valid` — the positive Pythagorean cone is invariant.
* `invMove_applyMove` — each move is inverted by an explicit integer matrix.
* `recover_applyWord` — a **linear-time seed-recovery algorithm** over `ℤ`:
  the control word is recovered exactly from a single observed state.
* `applyWord_injective` — the Berggren monoid acts freely on the cone
  (so the length-`k` search space really has `3^k` distinct states).
-/

open Cryptography
open BerggrenModular

/-! ## Moves -/












/-! ## The positive Pythagorean cone -/







/-! ## The exact linear classifier -/




/-! ## Words, orbits and seed recovery -/



@[simp]

theorem Cryptography.BerggrenModular.applyWord_cons(i : Move) (w : List Move) (v : Tri) :
    applyWord (i :: w) v = applyMove i (applyWord w v) := by sorry
