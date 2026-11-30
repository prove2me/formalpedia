-- Prove2me | Theorems.hex_f0.hex_ae.Thm_CriticalPortraits_betaRoot_not_mem
-- name    : CriticalPortraits.betaRoot_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T17:31:02.218316+00:00
-- url     : https://prove2.me/theorems/f0aeca25-4479-4e97-b1e7-6d949474ab60
-- title:
--   Critical Portraits: beta Root not mem
-- statement:
--   The root is never in `U`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Surjectivity.lean#L568-L578
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/CriticalPortraits/Surjectivity.lean#L568-L578

module
public import Definitions.hex_a4.hex_7e.Def_LeanPool_CriticalPortraits_Injectivity
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_4b.hex_c7.Def_LeanPool_CriticalPortraits_Surjectivity
set_option autoImplicit true
@[expose] public section
public section
open CriticalPortraits
open Finset
open scoped BigOperators
variable {d m : ℕ}

theorem CriticalPortraits.betaRoot_not_mem {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {U : Finset (ZMod (d * m))} (hcanon : LevelCanonical d m U) (x : ZMod (d * m)) :
    betaRoot hd hm hcanon x ∉ U := by sorry
