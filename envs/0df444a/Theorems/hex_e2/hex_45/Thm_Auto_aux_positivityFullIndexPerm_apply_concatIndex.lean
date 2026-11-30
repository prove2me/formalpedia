-- Prove2me | Theorems.hex_e2.hex_45.Thm_Auto_aux_positivityFullIndexPerm_apply_concatIndex
-- name    : Auto.aux_positivityFullIndexPerm_apply_concatIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:36:10.936477+00:00
-- url     : https://prove2.me/theorems/e2454ffa-8b0e-56bd-b3c5-633efff3e756
-- title:
--   Auto: aux positivity Full Index Perm apply concat Index
-- statement:
--   Auxiliary formula for the ambient index permutation on the head--tail
--   concatenation indices.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9476-L9482
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9476-L9482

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

theorem Auto.aux_positivityFullIndexPerm_apply_concatIndex (n k : ℕ) (hkn : k + 1 ≤ n)
    (i : Fin (k + 1)) (s : Fin (k + 1) ⊕ Fin (n - (k + 1))) :
    aux_positivityFullIndexPerm n k hkn i (aux_concatIndexEquiv n (k + 1) hkn s) =
      aux_concatIndexEquiv n (k + 1) hkn
        ((Equiv.sumCongr (aux_positivityIndexPerm k i)
          (Equiv.refl (Fin (n - (k + 1)))) ) s) := by sorry
