-- Prove2me | Theorems.hex_ea.hex_3d.Thm_UnitaryProducts_evolution_eq_of_solves_off_countable
-- name    : UnitaryProducts.evolution_eq_of_solves_off_countable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:20.258786+00:00
-- url     : https://prove2.me/theorems/ea3d7fec-74fb-534e-bfcd-32ab0651ab54
-- title:
--   Unitary Products: evolution eq of solves off countable
-- statement:
--   Supports the uniqueness half of the existence-and-uniqueness claim of §2.1 ("by that
--   uniqueness, only $V$"): two
--   continuous solutions of $iU' = HU$ from $1$, each off its own countable set, agree on $[0,T]$.
--
--   Reading the statement against the paper:
--   * The two candidates need not be unitary: only continuity on $[0,T]$, $U(0) = V(0) = 1$, and the
--     equation on $(0,T)$ outside the countable sets `S`, `R`, one-sided within $[0,T]$, are assumed.
--   * $H$ is only assumed Hermitian on $[0,T]$, with no regularity: this is stronger than the
--     uniqueness that §2.1 needs.
--
--   The proof takes a different route from the paper's, which cites Dieudonné's uniqueness theorem for
--   linear equations: (1) `norm_sub_evolutions_le` with $K = H$ and $\eta = 0$ gives
--   $\|U(t) - V(t)\| \le 0$; (2) behind it, for each vector $v$, $y = (U - V)v$ has
--   $\operatorname{Re}\langle y, -iHy\rangle = 0$ because $H$ is Hermitian, and a mean-value inequality
--   off a countable set bounds $\|y\|$ (`norm_sub_le_of_norm_sub_le_off_countable`).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedExistence.lean#L247-L257
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RegulatedExistence.lean#L247-L257

module
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.evolution_eq_of_solves_off_countable {H U V : ℝ → 𝕄} {T : ℝ}
    (S R : Set ℝ) (hS : S.Countable) (hR : R.Countable)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc 0 T)) (hVc : ContinuousOn V (Icc 0 T))
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Ioo 0 T, t ∉ R → HasDerivWithinAt V (-I • (H t * V t)) (Icc 0 T) t) :
    Set.EqOn U V (Icc 0 T) := by sorry
