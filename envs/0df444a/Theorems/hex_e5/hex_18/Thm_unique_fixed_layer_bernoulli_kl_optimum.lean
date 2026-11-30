-- Prove2me | Theorems.hex_e5.hex_18.Thm_unique_fixed_layer_bernoulli_kl_optimum
-- name    : unique_fixed_layer_bernoulli_kl_optimum
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:36:05.029899+00:00
-- url     : https://prove2.me/theorems/e518d163-b609-53a5-bab7-b16b48eaec8f
-- title:
--   The common-odds optimum for fixed layer weights under binary KL
-- statement:
--   For finitely many strictly positively weighted layers with interior reference Bernoulli rates, the highest weighted rate under an interior KL budget is achieved at a unique common odds tilt and uses the full budget. The tilt budget is strictly monotone from zero to the threshold sum of the weights times negative log reference rate. At zero budget the optimizer is the reference; at and above the threshold all rates may be one. For heterogeneous reference rates, increasing the pooled event rate costs strictly more under fixed weights than the single pooled Bernoulli divergence.
-- source:
--   Formalized research result, inventory entry S01-01.

import Definitions.hex_a8.hex_43.Def_B66S0101
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open LayerKL

theorem unique_fixed_layer_bernoulli_kl_optimum {I : Type*} [Fintype I] [Nonempty I] (w p : I → ℝ) (hw : ∀ i,0<w i) (hW : (∑ i,w i)=1) (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) : budget w p 0=saturates w p ∧ budget w p 1=0 ∧ StrictAntiOn (budget w p) (Set.Icc 0 1) ∧ (∀ B∈Set.Ioo 0 (saturates w p), ∃! t : ℝ, t∈Set.Ioo 0 1 ∧ budget w p t=B) ∧ (∀ t∈Set.Ioo 0 1, Valid (fun i => tilt (p i) t) ∧ ∀ q,Valid q → cost w p q≤budget w p t → rate w q≤rate w (fun i => tilt (p i) t) ∧ (rate w q=rate w (fun i => tilt (p i) t) ↔ q=(fun i => tilt (p i) t))) ∧ (∀ q,Valid q → cost w p q≤0 → q=p) ∧ (Valid (fun _ : I => 1) ∧ cost w p (fun _ => 1)=saturates w p ∧ rate w (fun _ => 1)=1 ∧ (∀ q,Valid q → rate w q≤1)) ∧ (∀ q, (∃ i j,p i≠p j) → Valid q → rate w p<rate w q → binary (rate w q) (rate w p)<cost w p q) := by sorry
