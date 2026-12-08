-- Prove2me | Theorems.hex_fd.hex_f5.Thm_CollectivityEntanglement_lemma_13
-- name    : CollectivityEntanglement.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:48.827537+00:00
-- url     : https://prove2.me/theorems/fdf5e90d-25be-5c34-8676-937d22be8ed3
-- title:
--   Lemma 13 — compressed complement fluctuations and the coupling square sums C_k(v,Y)
-- statement:
--   For all 0 ≤ k < s: Θ̄^{k→s}_v ≤ 2η_{k+1:s}√(ḡ^{(s)}/∆^{(s)})C_k(v,Y) and Θ̄^{0→s}_{v;v0} ≤ 2η_s√(ḡ^{(s)}/∆^{(s)})C_0(v,Y). Under the Kac interaction bound, C_k(v,Y) ≤ J^{(k)}[n^{(k)}]^{−β}[C_{D,α}F_α(ℓ_{k+1:s}, [n^{(k)}]^{1/D}) + C_D(µ_k − 1)ℓ_{k+1:s}^{(D−1)/2}].
--
--   Differences from the source:
--   - reading: C_{D,α}: the explicit value (S.267) for D/2 < α < (D+1)/2, "a generic geometric constant" outside this interval → ∃ C depending only on D and α, equal to the explicit (S.267) value when D/2 < α < (D+1)/2; reason: p. 31 (PDF 46): "outside it, that symbol retains its generic geometric-constant meaning"
--   - generalization: the MFRG hierarchy of Supplementary Note 4 with reference vectors the top eigenvectors of the stage ground states → any valid hierarchy given as data (exact tilings, cutoffs, unit reference vectors at every stage, coisometries V V† = 1, V†V = Π_{L_j,≤z}); lower-stage reference vectors arbitrary unit vectors; reason: the proof uses only the coisometry relations and that each reference vector is a unit vector (Eqs. (S.237), (S.332)); the paper’s construction is an instance
--   - encoding: stage lattices Λ^{(s)}, local spaces K_{s,i}, block maps V_{s+1,j}, effective terms (S.246) → Skeleton/Hierarchy data; effective terms written on the full stage-(s+1) space as V_{s+1}H́^{(s)}_{L_j}V_{s+1}† and V_{s+1}H́^{(s)}_{L_j,L_j′}V_{s+1}†; descendants D_{k←s}(v) computed from the parent maps; reason: Lean convention; the other block coisometries contribute V V† = 1, so these are the local terms ⊗ identity, same instances
--   - generalization: J^{(k)}_{ij} the stage-k Kac bounds of Eq. (S.258) → any family with ‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij} for the first two bounds; the Kac form for the third; reason: the proof of (S.442)-(S.443) uses only ‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij}; (S.444) is stated for the Kac form, as in the paper
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 13, p. 49 (PDF 64)

import Mathlib
import Definitions.hex_10.hex_8d.Def_CollectivityEntanglement_Transport

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 13 (Supplementary p. 49, PDF 64). For all `0 ≤ k < s`, if `H^{(s)}` satisfies (S.257) and has
a unique normalized ground state with gap `∆^{(s)}`, and `‖h^{(k)}_{ij}‖ ≤ J^{(k)}_{ij}`:
`Θ̄^{k→s}_v ≤ 2η_{k+1:s}(ḡ^{(s)}/∆^{(s)})^{1/2}C_k(v,Y)` and
`Θ̄^{0→s}_{v;v₀} ≤ 2η_s(ḡ^{(s)}/∆^{(s)})^{1/2}C₀(v,Y)`. Under the Kac interaction bound
`J^{(k)}_{ij} = J^{(k)}µ^{(k)}_{ij}r_{ij}^{−α}/[n^{(k)}]^β`:
`C_k(v,Y) ≤ J^{(k)}[n^{(k)}]^{−β}[C_{D,α}F_α(ℓ_{k+1:s}, [n^{(k)}]^{1/D}) + C_D(µ_k − 1)ℓ_{k+1:s}^{(D−1)/2}]`,
with `C_{D,α}` depending only on `D, α` (explicit, Eq. (S.267), for `D/2 < α < (D+1)/2`). -/
theorem lemma_13 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    ∃ C : ℝ, ((D : ℝ) / 2 < α → α < (D + 1) / 2 → C = CDalpha D α) ∧
    (∀ (d : ℕ), 2 ≤ d → ∀ (bc : BC) (ℓΛ : ℕ) (hℓ : 2 ≤ ℓΛ) (H : Hierarchy D ℓΛ d) (hH : H.IsValid)
    (h : TwoLocal (microDims D ℓΛ d)) (hh : h.IsValid)
      (Jb : (k : ℕ) → H.skel.Site k → H.skel.Site k → ℝ)
      (hJb : ∀ k (i j : H.skel.Site k), i ≠ j → opNorm ((H.stageH h k).h2 i j) ≤ Jb k i j)
      (k s : ℕ), k < s → s ≤ H.skel.depth →
      ∀ (Jbs : H.skel.Site s → H.skel.Site s → ℝ) (gs : ℝ), (H.stageH h s).LocalBound Jbs gs →
      ∀ (Ωs : Vec (H.dims s)) (Es Δs : ℝ), 0 < Δs →
        IsGappedGroundState (H.stageH h s).ham Ωs Es Δs →
      ∀ (v : H.skel.Site s) (Y : Finset (H.skel.Site s)), v ∉ Y →
        H.ThetaBar h k s v Y Ωs ≤
            2 * H.skel.eta k s * Real.sqrt (gs / Δs) * H.Ccoup Jb k s v Y ∧
          ∀ a b : Fin d, H.ThetaBarSeed h s v Y Ωs a b ≤
            2 * H.skel.eta 0 s * Real.sqrt (gs / Δs) * H.Ccoup Jb 0 s v Y) ∧
    (∀ (d : ℕ) (bc : BC) (ℓΛ : ℕ), 2 ≤ ℓΛ → ∀ (H : Hierarchy D ℓΛ d), H.IsValid →
      ∀ (k s : ℕ), k < s → s ≤ H.skel.depth →
      ∀ (Jk μk : ℝ), 0 ≤ Jk → 1 ≤ μk →
      ∀ (v : H.skel.Site s) (Y : Finset (H.skel.Site s)), v ∉ Y →
        H.Ccoup (fun k' i j => stageKac bc α Jk μk i j) k s v Y ≤
          Jk / (H.skel.nS k : ℝ) ^ beta D α *
            (C * FalphaL D α (H.skel.ellProd (k + 1) s) ((H.skel.nS k : ℝ) ^ ((1 : ℝ) / D)) +
              CD D * (μk - 1) * (H.skel.ellProd (k + 1) s : ℝ) ^ (((D : ℝ) - 1) / 2))) := by sorry

end CollectivityEntanglement
