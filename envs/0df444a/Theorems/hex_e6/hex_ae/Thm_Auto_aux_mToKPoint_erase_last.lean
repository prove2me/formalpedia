-- Prove2me | Theorems.hex_e6.hex_ae.Thm_Auto_aux_mToKPoint_erase_last
-- name    : Auto.aux_mToKPoint_erase_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:50:05.745793+00:00
-- url     : https://prove2.me/theorems/e6aed56d-2c48-5c2c-b803-b90e09f93aa1
-- title:
--   Auto: aux m To KPoint erase last
-- statement:
--   Auxiliary for Proposition `Auto.positivityM_memW0`, formalized as
--    `positivityM_nonnegative`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1657-L1728
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L1657-L1728

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToKPoint_erase_last (d : ℕ)
    (z : RealVector (d + 2) × ℝ) (q : ℝ) (r : RealVector d) :
    (eraseVector (Fin.last (d + 1))
        (mToKPoint (d + 2) (by omega) z
          ((aux_lastFibreEquiv d z.2).symm (q, r))).1,
      eraseVector (Fin.last (d + 1))
        (mToKPoint (d + 2) (by omega) z
          ((aux_lastFibreEquiv d z.2).symm (q, r))).2) =
      mToKPoint (d + 1) (by omega)
        (eraseVector (Fin.last (d + 1)) z.1, z.2 - q) r := by sorry
