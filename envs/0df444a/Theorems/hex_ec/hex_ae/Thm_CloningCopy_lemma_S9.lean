-- Prove2me | Theorems.hex_ec.hex_ae.Thm_CloningCopy_lemma_S9
-- name    : CloningCopy.lemma_S9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:08.347505+00:00
-- url     : https://prove2.me/theorems/ecae316e-9223-5d25-b52d-f19cac2b0c9b
-- title:
--   Lemma S9 — $\|B_0\|^2_{HS}\le\frac{\lambda_1+d+M-2}{M(\mu_1+d-2)}\sum_{i<d}\|(I\otimes E^{d,i}_\nu)B_0\|^2_{HS}$
-- statement:
--   Let $d\ge2$, $M\ge1$, $N\ge0$, let $\lambda\vdash_{d-1}N$ and $\mu\vdash_{d-1}N+M$ be partitions with at most $d-1$ rows, $\nu$ a length-$d$ staircase and $U:V^d_\mu\to V^d_\lambda\otimes V^d_\nu$ an isometric $\mathrm U(d)$-intertwiner (the setting of Lemma S8). With $B_q=(Q_{\lambda,0}\otimes Q_{\nu,q})UQ_{\mu,q}$ and $E^{d,i}_\kappa$ the action of $|d\rangle\langle i|$ on $V^d_\kappa$,
--
--   $$\|B_0\|_{HS}^2\le\frac{\lambda_1+d+M-2}{M(\mu_1+d-2)}\sum_{i=1}^{d-1}\big\|(I_{V^d_\lambda}\otimes E^{d,i}_\nu)B_0\big\|_{HS}^2.\qquad(\text{S131})$$
--
--   Differences from the source:
--   - reading: the printed lemma states no hypotheses → the setting of Lemma S8 in the binders: d ≥ 2, M ≥ 1, partitions λ ⊢_{d−1} N and µ ⊢_{d−1} N + M (Young diagrams with at most d − 1 rows), a length-d staircase ν, an isometric U(d)-intertwiner U : V^d_µ → V^d_λ ⊗ V^d_ν, B_q = (Q_{λ,0} ⊗ Q_{ν,q})UQ_{µ,q}; reason: the lemma is stated inside the proof of Lemma S8 (Sec. S5 B, PDF 20-22), whose hypotheses and Table S1 notation (PDF 18) govern it
--   - encoding: partitions λ ⊢_{d−1} N, µ ⊢_{d−1} N + M (identified up to trailing zeros) → Young diagrams L, Mu with L.card = N, Mu.card = N + M and at most {d−1} rows, read as length-d staircases by ofDiagram (zeros appended); λ_1 = L.rowLen 0; reason: Definition S5 identifies partitions that differ by trailing zeros; same objects
--   - encoding: Weyl module V^d_κ of a length-d staircase κ (defined in Refs. [4, 6]), with GT-adapted projectors → CloningCopy.WeylModule κ: the published Schur module of the partition κ + m(κ)·1 (m(κ) = max_i max(0, −κ_i)) in its orthonormal basis, with U(d) acting by det^{−m(κ)} · A^{⊗cells}; P^{d,l}, Q_{κ,q} as orthogonal projectors onto the U(d−l)-fixed and weight-q subspaces; E^{i,j}_κ = d/dt φ_κ(I + t|i⟩⟨j|) at t = 0; 0-based indices; reason: a unitary representation isomorphic to the paper's V^d_κ (same highest weight, z·I acts by z^{|κ|} as in (S4)); the projectors are the paper's in the GT convention (S91), (S111); every statement quantifies over all isometric intertwiners, so it is invariant under unitary change of model
--   - encoding: ‖A‖²_HS = Tr(A†A) → real part of LinearMap.trace of adjoint A ∘ A (hsNormSq); reason: Tr(A†A) is real and nonnegative; same value
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Lemma S9, p. 16

import Mathlib
import Definitions.hex_52.hex_09.Def_CloningCopy_Weyl

noncomputable section

open MixedCloning.Optimal
open scoped TensorProduct

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Lemma S9 (Supplemental Material, p. 16; PDF 22), in the setting of Lemma S8:
`‖B_0‖²_HS ≤ (λ_1 + d + M − 2)/(M(μ_1 + d − 2)) Σ_{i=1}^{d−1} ‖(I ⊗ E^{d,i}_ν) B_0‖²_HS`
(0-based: `E^{d,i}` is `glAction ν (d−1) i`, `i < d − 1`). -/
theorem lemma_S9 (d N M : ℕ) (hd : 2 ≤ d) (hM : 1 ≤ M)
    (L Mu : YoungDiagram) (hL : L.card = N) (hLh : L.colLen 0 ≤ d - 1)
    (hMu : Mu.card = N + M) (hMuh : Mu.colLen 0 ≤ d - 1) (nu : Staircase d)
    (U : WeylModule (ofDiagram d Mu) →ₗ[ℂ] WeylModule (ofDiagram d L) ⊗[ℂ] WeylModule nu)
    (hU : IsIsometricIntertwiner (ofDiagram d Mu) (ofDiagram d L) nu U) :
    hsNormSq (cgBlock (ofDiagram d Mu) (ofDiagram d L) nu U 0) ≤
      ((L.rowLen 0 : ℝ) + d + M - 2) / ((M : ℝ) * ((Mu.rowLen 0 : ℝ) + d - 2)) *
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d - 1),
        hsNormSq (TensorProduct.map (LinearMap.id : WeylModule (ofDiagram d L) →ₗ[ℂ] _)
          (glAction nu (⟨d - 1, by omega⟩ : Fin d) i) ∘ₗ cgBlock (ofDiagram d Mu) (ofDiagram d L) nu U 0)) := by sorry

end CloningCopy
