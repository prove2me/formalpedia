-- Prove2me | Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
-- name    : preimage_stdSimplex_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:00:49.869071+00:00
-- url     : https://prove2.me/theorems/f0e2cf0d-991f-59fd-bedd-c2e8dbdaebad
-- title:
--   preimage std Simplex perm: preimage std Simplex perm
-- statement:
--   The coordinate realization of the standard simplex is invariant under precomposition by a
--   permutation of its coordinates.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L35-L41
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/CoordinateRealization.lean#L35-L41

module
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation
public import Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
variable [Semiring R] [PartialOrder R]

theorem preimage_stdSimplex_perm (σ : Equiv.Perm ι) :
    (fun u : ι → R => u ∘ σ) ⁻¹' Convexity.StdSimplex.coordinateSet R ι = Convexity.StdSimplex.coordinateSet R ι := by sorry
