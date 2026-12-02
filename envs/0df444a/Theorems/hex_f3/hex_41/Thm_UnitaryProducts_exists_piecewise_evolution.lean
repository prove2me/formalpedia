-- Prove2me | Theorems.hex_f3.hex_41.Thm_UnitaryProducts_exists_piecewise_evolution
-- name    : UnitaryProducts.exists_piecewise_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:50.085569+00:00
-- url     : https://prove2.me/theorems/f341b703-91e5-5cce-93d5-19dc1b29088d
-- title:
--   Unitary Products: exists piecewise evolution
-- statement:
--   The evolution of a piecewise-constant family (the recursion after the existence-and-uniqueness
--   claim of §2.1): if $H = G_j$
--   on each open piece $(t_j, t_{j+1})$, $j < n$, of a partition with positive durations, there is a
--   continuous $U$ with $U(0) = 1$, $U(t_n)$ the product (2.5), and $iU' = HU$ on $[0, t_n]$ outside a
--   finite set (the switch times). $H$ is unconstrained at the switch times.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PartitionIndependent.lean#L32-L85
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/PartitionIndependent.lean#L32-L85

module
public import Mathlib.Analysis.Normed.Module.Dual
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.exists_piecewise_evolution {H : ℝ → 𝕄} {τ : ℕ → ℝ} {G : ℕ → 𝕄}
    (hτ : ∀ j, 0 < τ j) (n : ℕ)
    (hp : ∀ j < n, ∀ t ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)), H t = G j) :
    ∃ (U : ℝ → 𝕄) (S : Finset ℝ), Continuous U ∧ U 0 = 1 ∧
      U (switchTime τ n) = pieceProduct τ G n ∧
      (∀ t ∈ Icc 0 (switchTime τ n), t ∉ S → HasDerivAt U (-I • (H t * U t)) t) := by sorry
