-- Prove2me | Theorems.hex_f9.hex_dc.Thm_CollectivityEntanglement_lemma_9
-- name    : CollectivityEntanglement.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:22.814562+00:00
-- url     : https://prove2.me/theorems/f9dcf05f-0ee3-5323-86c7-38db364ca303
-- title:
--   Lemma 9 — geometric square sums for a cube and for blocks of an exact partition
-- statement:
--   For a cube B of side ℓ (in a lattice of side L): γ^{(2α)}_{B,B^c} ≤ C_{D,α}F_α(ℓ, L) + C_D(µ0 − 1)ℓ^{(D−1)/2}. For distinct blocks B_v, B_{v'} of an exact cubic partition into blocks of side ℓ, with R_{vv'} the coarse graph distance: γ^{(2α)}_{B_v,B_{v'}} ≤ (2D)^α ℓ^{D−α}R_{vv'}^{−α} if v' ∉ S̃_v, and ≤ C_{D,α}G_α(ℓ) + C_D(µ0 − 1)ℓ^{(D−1)/2} if v' ∈ S̃_v.
--
--   Differences from the source:
--   - reading: C_{D,α}: the explicit value (S.267) for D/2 < α < (D+1)/2, "a generic geometric constant" outside this interval → ∃ C depending only on D and α, equal to the explicit (S.267) value when D/2 < α < (D+1)/2; reason: p. 31 (PDF 46): "outside it, that symbol retains its generic geometric-constant meaning"
--   - encoding: "a cube B of side ℓ in a lattice of side L"; blocks B_v of an exact cubic partition and the coarse distance R_{vv′} → IsCube on the box of side L (1 ≤ ℓ ≤ L); blocks cubeBlock m v of the box of side m·L_c; R the graph distance of the coarse box with the same boundary condition; µ₀ ≥ 1; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 9, p. 31 (PDF 46)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 9 (Supplementary p. 31, PDF 46). For a cube `B` of side `ℓ` in a lattice of side `L`:
`γ^{(2α)}_{B,B^c} ≤ C_{D,α}F_α(ℓ, L) + C_D(µ₀ − 1)ℓ^{(D−1)/2}`. For distinct blocks `B_v, B_{v'}` of an
exact cubic partition into blocks of side `ℓ`, with `R_{vv'}` the coarse graph distance:
`γ^{(2α)}_{B_v,B_{v'}} ≤ (2D)^α ℓ^{D−α} R_{vv'}^{−α}` if `v' ∉ S̃_v`, and
`≤ C_{D,α}G_α(ℓ) + C_D(µ₀ − 1)ℓ^{(D−1)/2}` if `v' ∈ S̃_v`. Here `C_{D,α}` depends only on `D, α`
and is the explicit constant of Eq. (S.267) for `D/2 < α < (D+1)/2`. -/
theorem lemma_9 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    ∃ C : ℝ, (D / 2 < α → α < (D + 1) / 2 → C = CDalpha D α) ∧
    ∀ (bc : BC) (μ0 : ℝ), 1 ≤ μ0 →
      (∀ (L m : ℕ) (B : Finset (Site D L)), 1 ≤ m → m ≤ L → IsCube bc B m →
        sqSum bc α μ0 B Bᶜ ≤
          C * FalphaL D α m L + CD D * (μ0 - 1) * (m : ℝ) ^ (((D : ℝ) - 1) / 2)) ∧
      (∀ (m Lc : ℕ) (v v' : Site D Lc), 1 ≤ m → v ≠ v' →
        (¬ IsMoore bc v v' →
          sqSum bc α μ0 (cubeBlock (L := m * Lc) m v) (cubeBlock (L := m * Lc) m v') ≤
            (2 * D : ℝ) ^ α * (m : ℝ) ^ ((D : ℝ) - α) * (dist bc v v' : ℝ) ^ (-α)) ∧
        (IsMoore bc v v' →
          sqSum bc α μ0 (cubeBlock (L := m * Lc) m v) (cubeBlock (L := m * Lc) m v') ≤
            C * Galpha D α m + CD D * (μ0 - 1) * (m : ℝ) ^ (((D : ℝ) - 1) / 2))) := by sorry

end CollectivityEntanglement
