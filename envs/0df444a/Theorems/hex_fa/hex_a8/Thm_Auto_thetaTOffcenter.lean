-- Prove2me | Theorems.hex_fa.hex_a8.Thm_Auto_thetaTOffcenter
-- name    : Auto.thetaTOffcenter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:55:00.755279+00:00
-- url     : https://prove2.me/theorems/faa8624a-a1dd-5577-9da1-03eceee0bf57
-- title:
--   Auto: theta TOffcenter
-- statement:
--   **Lemma.**
--
--   Let $k\le-1$. Then for every $v\in\mathbb{R}^2$,
--
--   $$
--   2^{k/2}\int_1^2
--   \langle v_0-t2^{-k}\rangle^2
--   \langle v_1-t2^{-k}\rangle^2\,dt
--   \le C_{\text{lem:thetat\_offcenter}}
--   \left(
--   \langle v_0\rangle^{3/2}\langle v_1\rangle^{3/2}
--   +
--   \langle v_0+v_1\rangle^{3/2}\langle v_0-v_1\rangle^{3/2}
--   \right),
--   $$
--
--   where
--
--   $$
--   C_{\text{lem:thetat\_offcenter}}=133.
--   $$
--
--   See also `Auto.thetaTOffcenter`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L680-L842
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean#L680-L842

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section

theorem Auto.thetaTOffcenter (k : ℤ) (hk : k ≤ -1) (v₀ v₁ : ℝ) :
    Real.rpow 2 ((k : ℝ) / 2) *
        ∫ t : ℝ in Set.Icc 1 2,
          bracketBump (v₀ - t * ((2 : ℝ) ^ (-k))) ^ 2 *
            bracketBump (v₁ - t * ((2 : ℝ) ^ (-k))) ^ 2 ≤
      C_thetaTOffcenter *
        (Real.rpow (bracketBump v₀) (3 / 2 : ℝ) *
            Real.rpow (bracketBump v₁) (3 / 2 : ℝ) +
          Real.rpow (bracketBump (v₀ + v₁)) (3 / 2 : ℝ) *
            Real.rpow (bracketBump (v₀ - v₁)) (3 / 2 : ℝ)) := by sorry
