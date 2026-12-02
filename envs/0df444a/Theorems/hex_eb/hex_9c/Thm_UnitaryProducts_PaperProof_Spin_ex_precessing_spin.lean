-- Prove2me | Theorems.hex_eb.hex_9c.Thm_UnitaryProducts_PaperProof_Spin_ex_precessing_spin
-- name    : UnitaryProducts.PaperProof.Spin.ex_precessing_spin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:26:48.352846+00:00
-- url     : https://prove2.me/theorems/eb9c10d4-9bb7-536b-a301-d0c5b9e19749
-- title:
--   Spin: ex precessing spin
-- statement:
--   Example 5.2: the two limiting comparisons, retaining their closed forms as
--   extra conclusions. The endpoint
--   norms are those of the actual derivative of the Hamiltonian in the statement.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1248-L1290
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1248-L1290

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.ex_precessing_spin (ω θ : ℝ) :
    let H := fun s : ℝ ↦ (ω / 2 : ℝ) •
      (evol Z (θ * s / 2) * X * evol Z (-(θ * s / 2)))
    let V := fun T : ℕ ↦ evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2))
    let Uend := fun T : ℕ ↦ evol Z (θ / 2) * evol ((ω * T) • X - θ • Z) (1 / 2)
    (∀ T : ℕ, 0 < T → evolution H T T = Uend T) ∧
    (∀ T : ℕ, 0 < T → V T = evol Z (θ / 2) * step ω (θ / (2 * T)) ^ T) ∧
    (ω = π → Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) *
      ‖V (2 * k + 1) - Uend (2 * k + 1)‖) atTop
      (𝓝 ((1 / (2 * π) - 1 / π ^ 2) *
        (‖derivWithin H (Icc (0 : ℝ) 1) 0‖ + ‖derivWithin H (Icc (0 : ℝ) 1) 1‖) *
        Real.sqrt (1 + θ ^ 2 / (4 * (π - 2) ^ 2))))) ∧
    (ω = 2 * π → (∀ T j : ℕ, evol (H (j / T)) 1 = -1) ∧
      Tendsto (fun T : ℕ ↦ ‖V T - Uend T‖) atTop (𝓝 (2 * |Real.sin (θ / 4)|))) := by sorry
