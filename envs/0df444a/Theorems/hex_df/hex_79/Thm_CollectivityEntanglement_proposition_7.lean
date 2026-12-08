-- Prove2me | Theorems.hex_df.hex_79.Thm_CollectivityEntanglement_proposition_7
-- name    : CollectivityEntanglement.proposition_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:26:33.630754+00:00
-- url     : https://prove2.me/theorems/df799ba4-62c6-537d-a120-bb9fca8c6d41
-- title:
--   Proposition 7 — the three interaction recurrences J^{(s)}, µ_s
-- statement:
--   With c_int ≥ 1 fixed by (S.288) (depending only on D, α), (S.279) holds at every defined stage with: µ_s = 1, J^{(s)} = c_int^s J_K Z_s if D/2 < α < (D+1)/2; µ_s = 1, J^{(s)} = c_int^s J_K Z_s χ_s if α = (D+1)/2 < D; µ_s = µ0ℓ_{1:s}^{α−(D+1)/2}, J^{(s)} = c_int^s J Z_s if (D+1)/2 < α < D.
--
--   Differences from the source:
--   - reading: C_{D,α}: the explicit value (S.267) for D/2 < α < (D+1)/2, "a generic geometric constant" outside this interval → ∃ C depending only on D and α, equal to the explicit (S.267) value when D/2 < α < (D+1)/2; reason: p. 31 (PDF 46): "outside it, that symbol retains its generic geometric-constant meaning"
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - encoding: coupling constant J (positive, fixed) → 0 ≤ J; reason: nondegeneracy condition: for J < 0 the Kac bound (S.7) cannot hold for n ≥ 2, so no instance is excluded
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 7, p. 33 (PDF 48)

import Mathlib
import Definitions.hex_f1.hex_88.Def_CollectivityEntanglement_Hierarchy

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 7 (Supplementary p. 33, PDF 48). With `c_int ≥ 1` fixed by Eq. (S.288) (depending only
on `D` and `α`), the stage Kac bound (S.279) `‖h^{(s)}_{ij}‖ ≤ J^{(s)} µ^{(s)}_{ij} r_{ij}^{−α}/[n^{(s)}]^β`
holds at every defined stage with: `µ_s = 1`, `J^{(s)} = c_int^s J_K Z_s` if `D/2 < α < (D+1)/2`;
`µ_s = 1`, `J^{(s)} = c_int^s J_K Z_s χ_s` if `α = (D+1)/2 < D`; `µ_s = µ₀ℓ_{1:s}^{α−(D+1)/2}`,
`J^{(s)} = c_int^s J Z_s` if `(D+1)/2 < α < D`. Here `J_K = µ₀J`, and `c_int` is computed from the
constant `C_{D,α}` (explicit, Eq. (S.267), for `D/2 < α < (D+1)/2`; a constant depending only on
`D, α` otherwise). The hierarchy (tilings, cutoffs, unit reference vectors, coisometries) is
arbitrary data. -/
theorem proposition_7 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hαlow : (D : ℝ) / 2 < α) (hαD : α < D) :
    ∃ C : ℝ, 0 ≤ C ∧ (α < (D + 1) / 2 → C = CDalpha D α) ∧
    ∀ (d : ℕ) (J μ0 : ℝ), 2 ≤ d → 0 ≤ J → 1 ≤ μ0 →
    ∀ (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid),
      KacPairBound bc α J μ0 h →
      ∀ s, s ≤ H.skel.depth → ∀ i j : H.skel.Site s, i ≠ j →
        opNorm ((H.stageH h s).h2 i j) ≤
          if α < (D + 1) / 2 then
            stageKac bc α (cintOf D α C ^ s * JK J μ0 * H.skel.Zs s) 1 i j
          else if α = (D + 1) / 2 then
            stageKac bc α (cintOf D α C ^ s * JK J μ0 * H.skel.Zs s * H.skel.chi s) 1 i j
          else
            stageKac bc α (cintOf D α C ^ s * J * H.skel.Zs s)
              (μ0 * (H.skel.ellProd 1 s : ℝ) ^ (α - (D + 1) / 2)) i j := by sorry

end CollectivityEntanglement
