-- Prove2me | solution 1 for Catalog.Geometry.ShallowProductCoin.productCoin_depth_amplitude_sq_le_of_not_box
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:00:12.946154+00:00
-- url     : https://prove2.me/submissions/2f95f656-370b-4c55-bc68-f82708a88b73

/-
Adapted from the Aether Catalog, Geometry/ShallowProductCoinRigidity.lean.
Copyright (c) 2026. Released under the Apache 2.0 license.
Source revision: 53c2925a02.
-/

import Definitions.hex_72.hex_a1.Def_Geometry_ShallowProductCoinRigidity
import Theorems.hex_8d.hex_6c.Thm_Catalog_Geometry_ShallowProductCoin_productCoin_amplitude_sq_le_of_not_box
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

open scoped BigOperators
open Catalog.Geometry.ShallowProductCoin Finset

private lemma product_coin_unit {D : Type*} [Fintype D] {n : ℕ}
    (f : Fin n → D → ℝ) (hf : ∀ i, ∑ d, f i d ^ 2 = 1) :
    IsUnitCoin (depthCoin f) := by
  unfold IsUnitCoin depthCoin
  have hsplit : ∑ x : Fin n → D, (∏ i, f i (x i)) ^ 2 = ∏ i, ∑ d, (f i d) ^ 2 := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun x _ => (Finset.prod_pow _ _ _).symm
  rw [hsplit]
  simp [hf]

private lemma split_first_coordinate {D : Type*} {n : ℕ} (x : Fin (n + 1) → D) :
    peel n x = (x 0, fun i => x i.succ) := rfl

theorem solution {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (R : Finset (Fin (n + 1) → D)) (f : Fin (n + 1) → D → ℝ)
    (hf : ∀ i, ∑ d, f i d ^ 2 = 1)
    (hbox : ¬ IsBox (R.map (peel n).toEmbedding)) :
    resonanceAmplitude R (depthCoin f) ^ 2 ≤ (R.card : ℝ) - 1 / (9 * R.card) := by
  set R' := R.map (peel n).toEmbedding with hR'
  set g : (Fin n → D) → ℝ := depthCoin (fun i => f i.succ) with hg
  have hgu : ∑ z : Fin n → D, g z ^ 2 = 1 :=
    product_coin_unit (fun i => f i.succ) (fun i => hf i.succ)
  have hfu : ∑ d, f 0 d ^ 2 = 1 := hf 0
  have hamp : resonanceAmplitude R' (prodCoin (f 0) g) = resonanceAmplitude R (depthCoin f) := by
    unfold resonanceAmplitude
    rw [hR', Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_toEmbedding, split_first_coordinate, prodCoin, hg, depthCoin]
    rw [Fin.prod_univ_succ]
  have hcard : R'.card = R.card := by rw [hR', Finset.card_map]
  have hmain := productCoin_amplitude_sq_le_of_not_box R' (f 0) g hfu hgu hbox
  rw [hamp, hcard] at hmain
  exact hmain
