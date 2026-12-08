-- Prove2me | Theorems.hex_f1.hex_d3.Thm_CloningCopy_lemma_S8
-- name    : CloningCopy.lemma_S8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:02.679997+00:00
-- url     : https://prove2.me/theorems/f1d34b54-97c4-5e68-bca8-4aedf11a6b02
-- title:
--   Lemma S8 — one-step inequality $\le\frac{\lambda_1+d+M-2}{\lambda_1+d+2M-2}$
-- statement:
--   Let $d\ge2$ and $M\ge1$. For partitions $\lambda\vdash_{d-1}N$ and $\mu\vdash_{d-1}N+M$, a length-$d$ staircase $\nu$ and an isometric $\mathrm U(d)$-intertwiner $U:V^d_\mu\to V^d_\lambda\otimes V^d_\nu$,
--
--   $$\frac{\dim V^d_\lambda}{\dim V^d_\mu\,\dim V^{d-1}_\lambda}\operatorname{Tr}\!\big(U^\dagger(P^{d,d-1}_\lambda\otimes I_{V^d_\nu})UP^{d,d-1}_\mu\big)\le\frac{\lambda_1+d+M-2}{\lambda_1+d+2M-2}.\qquad(\text{S103})$$
--
--   Differences from the source:
--   - encoding: Lemma S8 for partitions λ ⊢_{d−1} N, µ ⊢_{d−1} N + M (d, M implicit) → binders d ≥ 2 and M ≥ 1; reason: d ≥ 2 makes U(d−1) and the denominator d − 2 + … meaningful (for d = 1, λ ⊢_0 N and µ ⊢_0 N + M force M = 0); M ≥ 1 is the standing 'M additional copies' and only excludes the degenerate M = 0
--   - encoding: partitions λ ⊢_{d−1} N, µ ⊢_{d−1} N + M (identified up to trailing zeros) → Young diagrams L, Mu with L.card = N, Mu.card = N + M and at most {d−1} rows, read as length-d staircases by ofDiagram (zeros appended); λ_1 = L.rowLen 0; reason: Definition S5 identifies partitions that differ by trailing zeros; same objects
--   - encoding: Weyl module V^d_κ of a length-d staircase κ (defined in Refs. [4, 6]), with GT-adapted projectors → CloningCopy.WeylModule κ: the published Schur module of the partition κ + m(κ)·1 (m(κ) = max_i max(0, −κ_i)) in its orthonormal basis, with U(d) acting by det^{−m(κ)} · A^{⊗cells}; P^{d,l}, Q_{κ,q} as orthogonal projectors onto the U(d−l)-fixed and weight-q subspaces; E^{i,j}_κ = d/dt φ_κ(I + t|i⟩⟨j|) at t = 0; 0-based indices; reason: a unitary representation isomorphic to the paper's V^d_κ (same highest weight, z·I acts by z^{|κ|} as in (S4)); the projectors are the paper's in the GT convention (S91), (S111); every statement quantifies over all isometric intertwiners, so it is invariant under unitary change of model
--   - encoding: Tr(U†(P ⊗ I)UP) → real part of the trace of U† ∘ (P ⊗ id) ∘ U ∘ P; dimensions are finranks cast to ℝ; reason: the trace is real (equal to ‖(P⊗I)UP‖²_HS); same value
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Lemma S8, p. 14

import Mathlib
import Definitions.hex_52.hex_09.Def_CloningCopy_Weyl

noncomputable section

open MixedCloning.Optimal
open scoped TensorProduct

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Lemma S8 (Supplemental Material, p. 14; PDF 20), one-step inequality: for partitions
`λ ⊢_{d−1} N`, `μ ⊢_{d−1} N + M`, a length-`d` staircase `ν` and an isometric `U(d)`-intertwiner
`U : V^d_μ → V^d_λ ⊗ V^d_ν`,
`dim V^d_λ / (dim V^d_μ · dim V^{d−1}_λ) · Tr(U†(P^{d,d−1}_λ ⊗ I)U P^{d,d−1}_μ)
  ≤ (λ_1 + d + M − 2)/(λ_1 + d + 2M − 2)`. -/
theorem lemma_S8 (d N M : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M)
    (L Mu : YoungDiagram) (hL : L.card = N) (hLh : L.colLen 0 ≤ d - 1)
    (hMu : Mu.card = N + M) (hMuh : Mu.colLen 0 ≤ d - 1) (nu : Staircase d)
    (U : WeylModule (ofDiagram d Mu) →ₗ[ℂ] WeylModule (ofDiagram d L) ⊗[ℂ] WeylModule nu)
    (hU : IsIsometricIntertwiner (ofDiagram d Mu) (ofDiagram d L) nu U) :
    (weylDim (ofDiagram d L) : ℝ) /
        ((weylDim (ofDiagram d Mu) : ℝ) * (weylDim (ofDiagram (d - 1) L) : ℝ)) *
      (LinearMap.trace ℂ (WeylModule (ofDiagram d Mu))
        (LinearMap.adjoint (𝕜 := ℂ) (E := WeylModule (ofDiagram d Mu))
            (F := WeylModule (ofDiagram d L) ⊗[ℂ] WeylModule nu) U ∘ₗ
          TensorProduct.map (branchProj (ofDiagram d L) (d - 1))
            (LinearMap.id : WeylModule nu →ₗ[ℂ] WeylModule nu) ∘ₗ
          U ∘ₗ branchProj (ofDiagram d Mu) (d - 1))).re ≤
      ((L.rowLen 0 : ℝ) + d + M - 2) / ((L.rowLen 0 : ℝ) + d + 2 * M - 2) := by sorry

end CloningCopy
