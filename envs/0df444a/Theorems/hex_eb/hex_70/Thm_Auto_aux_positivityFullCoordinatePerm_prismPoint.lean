-- Prove2me | Theorems.hex_eb.hex_70.Thm_Auto_aux_positivityFullCoordinatePerm_prismPoint
-- name    : Auto.aux_positivityFullCoordinatePerm_prismPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:42:45.096723+00:00
-- url     : https://prove2.me/theorems/eb70a51d-c42f-5c11-be35-0a2d997dc2a5
-- title:
--   Auto: aux positivity Full Coordinate Perm prism Point
-- statement:
--   Auxiliary transport of one prism point under the ambient positivity
--   permutation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9586-L9597
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9586-L9597

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_positivityFullCoordinatePerm_prismPoint (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (y : RealVector (k + 1) × RealVector (k + 1))
    (x : RealVector (n - (k + 1) + 1)) (h : Fin (k + 1) → Fin 2)
    (j : Fin (n - (k + 1) + 1)) :
    aux_positivityFullCoordinatePerm n k hkn i
      (prismPoint (n := n) (k := k + 1) (by omega) hkn y x h j) =
      prismPoint (n := n) (k := k + 1) (by omega) hkn
        (aux_positivityCoordinatePerm k i y.1, aux_positivityCoordinatePerm k i y.2) x
        (aux_positivityCubeEquiv k i h) j := by sorry
