-- Prove2me | Theorems.hex_cb.hex_59.Thm_ToricCode_d2_ne_zero_iff
-- name    : ToricCode.d2_ne_zero_iff
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-17T12:31:23.482338+00:00
-- url     : https://prove2.me/theorems/cb591468-dba3-4885-ad11-0809a17ad52f
-- title:
--   Incidence criterion for the face boundary map.
-- statement:
--   Incidence criterion for the face boundary map.
--
--   ```lean
--   theorem ToricCode.d2_ne_zero_iff(f : Face M N) (b : Bool) (u : ZMod M × ZMod N) :
--       d2 M N (b, u) f ≠ 0 ↔ (u = f ∨ u = f + step M N (!b)) := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Geometry/ToricCode/Locality.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Geometry/ToricCode/Locality.lean#L66

-- Thm stub generated from Geometry/ToricCode/Locality.lean
import Mathlib
import Definitions.hex_18.hex_b4.Def_Geometry_ToricCode_Basic
import Definitions.hex_17.hex_ed.Def_Geometry_ToricCode_Locality
/-!
# Bounded local geometry of the square torus cellulation

The previous research cycle explicitly flagged that its counterexamples were
*not* claimed to come from bounded-degree local cellulations, and listed
"bounded face size and bounded vertex degree" as a missing ingredient.  This
file supplies exactly that data for the square torus, for every `M, N ≥ 2`:

* `vertex_degree_eq_four` : every `Z`-stabilizer (vertex) acts on exactly `4`
  qubits;
* `face_size_eq_four` : every `X`-stabilizer (face) acts on exactly `4` qubits;
* `qubit_Z_degree_eq_two` and `qubit_X_degree_eq_two` : every qubit is touched
  by exactly `2` checks of each type.

Hence the toric code is an LDPC code with all check weights and qubit degrees
bounded by `4`, uniformly in `M` and `N`.  Combined with `ToricCode.Distance` this makes
the family a genuine geometric witness: bounded local geometry, fixed genus one,
and unbounded distance.
-/

-- open removed: section is not a namespace

open ToricCode

variable (M N : ℕ) [NeZero M] [NeZero N]


variable (hM : 2 ≤ M) (hN : 2 ≤ N)

include hM hN



omit [NeZero M] [NeZero N] in

theorem ToricCode.d2_ne_zero_iff(f : Face M N) (b : Bool) (u : ZMod M × ZMod N) :
    d2 M N (b, u) f ≠ 0 ↔ (u = f ∨ u = f + step M N (!b)) := by sorry
