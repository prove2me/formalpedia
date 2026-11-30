-- Prove2me | Theorems.hex_f1.hex_db.Thm_SNumbers_Lifting_norm_liftA_le
-- name    : SNumbers.Lifting.norm_liftA_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T02:51:39.602559+00:00
-- url     : https://prove2.me/theorems/f1dbd4bf-5ca3-4e4d-83e3-1289858aee5f
-- title:
--   Lifting: norm lift A le
-- statement:
--   The lift has norm at most `‖c‖`: `‖T_{A,c}‖ ≤ ‖c‖`.
--
--   Source: https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L396-L398
-- source:
--   https://github.com/mario-ullrich/Lean-SNumbers/blob/b3f7bb9524bafdfa5a8fba877fef02ea5a950ebd/SNumbers/KolmogorovLifting.lean#L396-L398

module
public import Definitions.hex_73.hex_48.Def_SNumbers_Approximation
public import Definitions.hex_14.hex_0c.Def_SNumbers_Kolmogorov
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.RieszLemma
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Definitions.hex_cd.hex_e9.Def_SNumbers_KolmogorovLifting
set_option autoImplicit true
@[expose] public section
public section
universe u
open scoped Cardinal NNReal ENNReal
open ContinuousLinearMap
open SNumbers
open SNumbers.Lifting
variable {𝕜 : Type u} [NontriviallyNormedField 𝕜]
variable {X Y : Type u}
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [CompleteSpace X]
variable {𝕜 : Type u} [DenselyNormedField 𝕜] [CompleteSpace 𝕜]
variable {W X Y Z : Type u}
variable [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
variable [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
omit [CompleteSpace W] [CompleteSpace X]

theorem SNumbers.Lifting.norm_liftA_le (A : W →L[𝕜] X) {c : 𝕜} (hc : ‖A‖ ≤ ‖c‖) (hc_ne : c ≠ 0) :
    ‖liftA A hc hc_ne‖ ≤ ‖c‖ := by sorry
