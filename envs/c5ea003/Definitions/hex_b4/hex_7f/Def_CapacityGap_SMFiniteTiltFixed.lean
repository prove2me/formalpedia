-- Prove2me | Definitions.hex_b4.hex_7f.Def_CapacityGap_SMFiniteTiltFixed
-- name    : CapacityGap_SMFiniteTiltFixed
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:11:12.920532+00:00
-- url     : https://prove2.me/theorems/b47fb17a-98fa-59f8-8108-cdbdb0997daa
-- title:
--   The fixed-mask gain statement used by the finite tilt
-- statement:
--   The fixed-mask gain statement used by the finite tilt.
--
--   The gain in bits at the fixed mask, before averaging over masks.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltFixed.lean

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_f0.hex_8d.Def_CapacityGap_NonadditiveSingleWeight
import Definitions.hex_db.hex_11.Def_CapacityGap_SMFiniteTiltDefs
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The fixed-mask gain statement used by the finite tilt. -/
noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder

/-- The gain in bits at the fixed mask, before averaging over masks. -/
def FixedMaskGain {p m : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
    (U : (Fin m → ZMod p) → unitary (Mat d)) (ρ : DensityMatrix d)
    (T : Fin m → Bool) {r : ℕ} (e : Fin r ≃ {i : Fin m // i ∉ trueSites T}) (J η : ℝ) : Prop :=
  (Real.log (Fintype.card d) - (coreState U ρ (trueSites T)).vonNeumann)/Real.log 2 +
    ∑ j, gain p η J⁻¹
      (collision (coreState U ρ (insert (e j).val (trueSites T))) (coreState U ρ (trueSites T))) ≤
    Real.logb 2 (exteriorMoment U ρ (trueSites T) e (Fintype.card d) J η)

end Nonadditivity.SMFiniteTilt


