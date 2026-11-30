-- Prove2me | Theorems.hex_f7.hex_30.Thm_SYK_hermiteMulti_vertex_flip
-- name    : SYK.hermiteMulti_vertex_flip
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:00:39.020859+00:00
-- url     : https://prove2.me/theorems/f730690f-1164-5232-9c7f-a5b9c10e7f11
-- title:
--   SYK: hermite Multi vertex flip
-- statement:
--   Flipping the interactions containing vertex x negates a Hermite monomial
--   whose degree at x is odd.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L446-L465
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/CliffordSignParity.lean#L446-L465

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK

theorem SYK.hermiteMulti_vertex_flip {N q : ℕ} (α : InteractionIndex N q → ℕ)
    (x : Fin N) (hx : Odd (∑ I with x ∈ I.1, α I))
    (g : InteractionIndex N q → ℝ) :
    hermiteMulti α (fun I => (if x ∈ I.1 then -1 else 1) * g I) =
      -hermiteMulti α g := by sorry
