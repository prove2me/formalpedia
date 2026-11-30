-- Prove2me | Theorems.hex_2e.hex_aa.Thm_mme_piTensorProduct_map_eq_zero_of_selected_basis_singletons_at_mode
-- name    : mme_piTensorProduct_map_eq_zero_of_selected_basis_singletons_at_mode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-08-27T20:53:27.764447+00:00
-- url     : https://prove2.me/theorems/2eaa96b7-fb27-41cf-837b-fd40aa281ae8
-- title:
--   Selected singleton slices control an arbitrary tensor mode
-- statement:
--   Let $S$ and $U$ be order-$d$ tensors and choose any mode $r$. Suppose the mode-$r$ map factors through a finite based space $Z$ and a selector that kills every basis vector outside a predicate $P$. If the mapped tensor vanishes after restricting mode $r$ to each singleton basis vector satisfying $P$, then the complete mapped tensor vanishes. All other mode maps and the chosen mode $r$ are arbitrary. This is the mode-symmetric finite basis expansion needed to analyze simultaneous X-, Y-, and Z-word filters.

import Definitions.hex_69.hex_f3.Def_mme_dwz_basis_label_projection
import Definitions.hex_e6.hex_90.Def_mme_tensor

open MME Module PiTensorProduct

universe u

set_option autoImplicit false

theorem mme_piTensorProduct_map_eq_zero_of_selected_basis_singletons_at_mode
    {K : Type u} [Field K] {d : ℕ}
    {S U : TensorObj K d} {Z I : Type u}
    [AddCommGroup Z] [Module K Z]
    [Fintype I] [DecidableEq I]
    (slot : Fin d)
    (b : Basis I K Z) (allowed : I → Prop)
    [DecidablePred allowed]
    (pre : S.V slot →ₗ[K] Z) (select : Z →ₗ[K] U.V slot)
    (maps : ∀ i : Fin d, S.V i →ₗ[K] U.V i)
    (hslot : maps slot = select.comp pre)
    (hdisallowed : ∀ j : I, ¬ allowed j → select (b j) = 0)
    (hzero : ∀ j : I, allowed j →
      let singleton : Z →ₗ[K] Z :=
        MME.DWZComponentRestriction.basisLabelProjection b id {j}
      PiTensorProduct.map
        (Function.update maps slot
          ((select.comp singleton).comp pre)) S.t = 0) :
    PiTensorProduct.map maps S.t = 0 := by
  sorry
