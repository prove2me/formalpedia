-- Prove2me | Theorems.hex_ea.hex_ca.Thm_UnitaryProducts_Paper_evolution_spec
-- name    : UnitaryProducts.Paper.evolution_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:17:51.978105+00:00
-- url     : https://prove2.me/theorems/eaca9feb-7dd2-5584-a4c4-e1ca9ad73a39
-- title:
--   Paper: evolution spec
-- statement:
--   The evolution of a regulated time-dependent Hamiltonian satisfies (2.1).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L107-L113
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L107-L113

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.evolution_spec {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) (hr : IsRegulated H 0 1) :
    IsEvolution (fun t ↦ H (t / T)) (evolution H T) 0 T := by sorry
