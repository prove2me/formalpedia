-- Prove2me | Theorems.hex_f2.hex_b1.Thm_HarrowThesis_WignerEckart_eq_7_8
-- name    : HarrowThesis.WignerEckart.eq_7_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:05.356878+00:00
-- url     : https://prove2.me/theorems/f2b1b4b1-d933-578e-9a7c-64aee3a34588
-- title:
--   Eq. (7.8) — $P_\lambda\downarrow_{S_{n-1}}\cong\bigoplus_{\mu\in\lambda-\square}P_\mu$, multiplicity-free
-- statement:
--   Let $\lambda$ be a partition of $n+1$ and embed $S_n\subset S_{n+1}$ as the permutations fixing the last point. Then the restriction of the Specht module $P_\lambda$ to $S_n$ is multiplicity-free and
--   $$P_\lambda\big\downarrow_{S_n}\;\cong_{S_n}\;\bigoplus_{\mu\in\lambda-\square}P_\mu,$$
--   where $\lambda-\square$ is the set of partitions of $n$ obtained by removing one box from $\lambda$.
--
--   Differences from the source:
--   - encoding: λ ∈ I_n, n ≥ 1, restriction to S_{n−1} → λ ⊢ n + 1 for every n ≥ 0, restriction to S_n; reason: a shift of index
--   - encoding: λ − □ = I_n ∩ {λ − e_j}; ≅_{S_{n−1}} → partitions μ ⊢ n whose diagram lies inside that of λ; a linear isomorphism intertwining the actions from the direct sum over λ − □; reason: a diagram of n boxes inside one of n + 1 boxes is λ with one removable box deleted; same instances
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (7.8), p. 143

import Mathlib
import Definitions.hex_1d.hex_70.Def_HarrowThesis_WignerEckart_Basic

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace HarrowThesis.WignerEckart

open QAlgorithms.Schur
open scoped DirectSum

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (7.8), p. 143. For `λ ⊢ n + 1`, the restriction of
the Specht module `P_λ` to `S_n ⊂ S_{n+1}` (the permutations fixing the last point) is
multiplicity-free: `P_λ↓_{S_n} ≅_{S_n} ⨁_{μ ∈ λ − □} P_μ`, where `λ − □` is the set of
partitions of `n` obtained from `λ` by removing one box. -/
theorem eq_7_8 (n : ℕ) (lam : Partition (n + 1) (n + 1)) :
    RepIso
      (directSumAction (Vi := fun mu : RemoveBox lam => ↥(spechtSpace mu.val))
        (fun mu σ => spechtRepresentation mu.val σ))
      (fun σ : Equiv.Perm (Fin n) => spechtRepresentation lam (youngSubgroupEmbed n 1 (σ, 1))) := by sorry

end HarrowThesis.WignerEckart
