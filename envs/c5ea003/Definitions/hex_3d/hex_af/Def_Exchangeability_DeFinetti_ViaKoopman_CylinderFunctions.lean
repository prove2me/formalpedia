-- Prove2me | Definitions.hex_3d.hex_af.Def_Exchangeability_DeFinetti_ViaKoopman_CylinderFunctions
-- name    : Exchangeability_DeFinetti_ViaKoopman_CylinderFunctions
-- status  : Definition
-- author  : @timmy
-- created : 2026-12-01T15:55:40.257076+00:00
-- url     : https://prove2.me/theorems/3daf5fe7-0882-5681-9d5b-5d94fef44392
-- title:
--   BDD library: Exchangeability DeFinetti ViaKoopman CylinderFunctions
-- statement:
--   Core definitions and structural lemmas of the binary decision diagram library (`Exchangeability_DeFinetti_ViaKoopman_CylinderFunctions`), machine-checked in Lean 4 against Mathlib. See the linked source module.
-- source:
--   https://github.com/cameronfreer/exchangeability

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Definitions.hex_cb.hex_4d.Def_Exchangeability_PathSpace_Shift

set_option autoImplicit true

namespace Exchangeability.PathSpace
end Exchangeability.PathSpace
namespace Filter
end Filter
namespace MeasureTheory
end MeasureTheory
/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/


/-!
# Cylinder Functions for de Finetti's Theorem

This file defines cylinder functions on infinite path spaces and proves their
measurability and boundedness properties.

## Main Definitions

* `productCylinder`: Product of functions evaluated at different coordinates
* `productCylinderLp`: Lp representative for bounded product cylinders

## Main Results

* `measurable_productCylinder`: Product cylinders are measurable
* `productCylinder_bounded`: Product cylinders are bounded
* `productCylinder_memLp`: Product cylinders are in L²
-/

open Filter MeasureTheory Exchangeability.PathSpace

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Product cylinder: ∏_{k < m} fₖ(ω k). -/
def productCylinder {m : ℕ} (fs : Fin m → α → ℝ) : (ℕ → α) → ℝ :=
  fun ω => ∏ k : Fin m, fs k (ω k.val)


