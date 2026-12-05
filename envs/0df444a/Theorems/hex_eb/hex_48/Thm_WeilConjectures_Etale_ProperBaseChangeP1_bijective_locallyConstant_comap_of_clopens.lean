-- Prove2me | Theorems.hex_eb.hex_48.Thm_WeilConjectures_Etale_ProperBaseChangeP1_bijective_locallyConstant_comap_of_clopens
-- name    : WeilConjectures.Etale.ProperBaseChangeP1.bijective_locallyConstant_comap_of_clopens
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:16.772958+00:00
-- url     : https://prove2.me/theorems/eb48e5e0-a3e6-5705-90a3-65b8c6a7eed4
-- title:
--   Locally constant functions along a map bijective on clopen subsets
-- statement:
--   Let $g:S\to T$ be continuous with $S$ compact. If preimage along $g$ is injective on clopen subsets of $T$ and every clopen subset of $S$ is the preimage of a clopen subset of $T$, then pullback of locally constant $M$-valued functions along $g$ is bijective for every type $M$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
universe u v
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

theorem WeilConjectures.Etale.ProperBaseChangeP1.bijective_locallyConstant_comap_of_clopens [CompactSpace S] (g : C(S, T))
    (hinj : ∀ U V : Set T, IsClopen U → IsClopen V → g ⁻¹' U = g ⁻¹' V → U = V)
    (hsurj : ∀ W : Set S, IsClopen W → ∃ U : Set T, IsClopen U ∧ g ⁻¹' U = W) (M : Type v) :
    Function.Bijective (fun f : LocallyConstant T M ↦ f.comap g) := by sorry
