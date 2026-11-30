-- Prove2me | Theorems.hex_de.hex_21.Thm_Phillips_summable_norm_eval
-- name    : Phillips.summable_norm_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:09.20824+00:00
-- url     : https://prove2.me/theorems/de21d7e5-cc2a-53aa-acbc-fdb3f66eb257
-- title:
--   Phillips: summable norm eval
-- statement:
--   The atomic coefficients of any bounded functional on `ℓ∞` are in `ℓ¹`.
--   This requires no convergence hypothesis on a sequence of functionals.
--
--   Source: https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L442-L444
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/Background/Phillips.lean#L442-L444

module
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter
open scoped BigOperators Topology
set_option maxHeartbeats 800000
open Phillips
open Filter
open scoped BigOperators Topology
variable {𝕜 : Type*} [RCLike 𝕜]

theorem Phillips.summable_norm_eval (φ : Linfty 𝕜 →L[𝕜] 𝕜) :
    Summable (fun k : ℕ => ‖φ (e k)‖) := by sorry
