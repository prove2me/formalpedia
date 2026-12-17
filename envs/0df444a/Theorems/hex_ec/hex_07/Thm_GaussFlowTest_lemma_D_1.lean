-- Prove2me | Theorems.hex_ec.hex_07.Thm_GaussFlowTest_lemma_D_1
-- name    : GaussFlowTest.lemma_D_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:29.460496+00:00
-- url     : https://prove2.me/theorems/ec0703d9-eef2-57cf-ae45-caa3969c545b
-- title:
--   Lemma D.1 — the sphere gradient of the rejection probability is $\nabla R(\psi)=-2q\,\chi_\psi$
-- statement:
--   Let $q\ge1$, let $P$ be an orthogonal projector on $H^{\otimes q}$ that commutes with the copy permutations, and let $\psi$ be a unit vector. The correction $\chi_\psi=(\langle\psi|^{\otimes(q-1)}\otimes I)P\psi^{\otimes q}-p(\psi)\psi$ (D.3a) exists, satisfies $\langle\psi,\chi_\psi\rangle=0$ (D.3b), and on the unit sphere with the real metric $\operatorname{Re}\langle u,v\rangle$ the gradient of $R(\psi)=\|(I-P)\psi^{\otimes q}\|^2$ is $-2q\chi_\psi$ (D.4): along every curve of unit vectors through $\psi$ with velocity $v$ at $0$, $\tfrac{d}{dt}R(\psi(t))|_{0}=\operatorname{Re}\langle-2q\chi_\psi,v\rangle$.
--
--   Differences from the source:
--   - encoding: Hilbert space $H$ and $H^{\otimes q}$ → $\ell^2(\iota)$ and $\ell^2(\mathrm{Fin}\,q\to\iota)$, copies 0-based, projectors given by their closed ranges; reason: every Hilbert space has an orthonormal basis; same instances
--   - encoding: $\chi_\psi$ as a partial contraction → `IsChi`: $\langle v,\chi\rangle=\langle\psi^{\otimes(q-1)}\otimes v,P\psi^{\otimes q}\rangle-p(\psi)\langle v,\psi\rangle$ for all $v$, with existence stated; reason: Riesz representation; the same vector
--   - generalization: derivative along smooth curves of unit vectors → derivative identity along every curve of unit vectors differentiable at $0$; reason: every smooth curve is differentiable at 0, so the Lean conclusion implies the source's
-- source:
--   arXiv:2609.40270v1, Lemma D.1, p. 24

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma D.1** (first variation of the rejection probability), arXiv:2609.40270v1, p. 24.
For a permutation-invariant acceptance projector on `H^{⊗q}` and a unit `ψ`, the correction `χ_ψ`
of (D.3a) exists, is orthogonal to `ψ` (D.3b), and `∇R(ψ) = −2q χ_ψ` on the unit sphere with the
real metric `Re⟨u, v⟩` (D.4). -/
theorem lemma_D_1 {ι : Type*} (q : ℕ) (hq : 1 ≤ q) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (hK : PermInvariant K) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    (∃ χ : Ell2 ι, IsChi K ψ χ) ∧
      ∀ χ : Ell2 ι, IsChi K ψ χ →
        inner ℂ ψ χ = 0 ∧ IsSphereGrad (rejProb K) ψ ((-(2 * (q : ℂ))) • χ) := by sorry

end GaussFlowTest
