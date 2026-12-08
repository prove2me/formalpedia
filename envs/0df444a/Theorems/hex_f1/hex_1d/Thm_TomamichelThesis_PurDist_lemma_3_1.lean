-- Prove2me | Theorems.hex_f1.hex_1d.Thm_TomamichelThesis_PurDist_lemma_3_1
-- name    : TomamichelThesis.PurDist.lemma_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:27:36.041485+00:00
-- url     : https://prove2.me/theorems/f11d8b36-cbbb-5e1a-8ccd-daddfcce5914
-- title:
--   Lemma 3.1 — $F(\rho,\tau)=F(\hat\rho,\hat\tau)=\|\sqrt\rho\sqrt\tau\|_1+\sqrt{(1-\operatorname{tr}\rho)(1-\operatorname{tr}\tau)}$
-- statement:
--   Let $\rho,\tau\in\mathcal S_\le(\mathcal H)$. Then
--   $$F(\rho,\tau)=F(\hat\rho,\hat\tau)=\big\|\sqrt\rho\sqrt\tau\big\|_1+\sqrt{(1-\operatorname{tr}\rho)(1-\operatorname{tr}\tau)},\qquad(3.6)$$
--   where $\hat\rho:=\rho\oplus(1-\operatorname{tr}\rho)$ and $\hat\tau:=\tau\oplus(1-\operatorname{tr}\tau)$ are states on $\mathcal H\oplus\mathbb C$, and $F$ is the generalized fidelity of Definition 3.2 (a supremum over embeddings).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ (Section 3.2, p. 47; Section 2.2, p. 34); S≤(H) = {ρ ∈ P(H) : 0 < tr ρ ≤ 1} (p. 35) → H = ℂ^n, H′ = ℂ^m for finite index types n, m; H ⊗ H′ = ℂ^(n × m); operators are complex matrices; ρ ∈ S≤(H) is IsSubNormalized ρ (PosSemidef, 0 < Re tr ρ ≤ 1); √· and ‖·‖₁ by the continuous functional calculus; reason: every finite-dimensional Hilbert space is unitarily isomorphic to some ℂ^n and the trace of a positive operator is real; same instances
--   - encoding: ρ̂ = ρ ⊕ (1 − tr ρ) on H ⊕ ℂ → hatExt ρ, the block matrix fromBlocks ρ 0 0 (1 − tr ρ) indexed by n ⊕ Unit; reason: H ⊕ ℂ = ℂ^(n ⊕ Unit); same operator
-- source:
--   arXiv:1203.2142v2, Lemma 3.1, p. 49

import Mathlib
import Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators
import Definitions.hex_5a.hex_5c.Def_TomamichelThesis_PurDist_hatExt

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Lemma 3.1**, Tomamichel, arXiv:1203.2142v2, p. 49. For `ρ, τ ∈ S≤(H)`,
`F(ρ, τ) = F(ρ̂, τ̂) = ‖√ρ √τ‖₁ + √((1 − tr ρ)(1 − tr τ))` (3.6), where
`ρ̂ := ρ ⊕ (1 − tr ρ)` and `τ̂ := τ ⊕ (1 − tr τ)` live on `H ⊕ ℂ` and `F` is the supremum of
Definition 3.2 (`TomamichelThesis.Smooth.genFidelity`, the fidelity in the purified distance). -/
theorem lemma_3_1 {n : Type} [Fintype n] [DecidableEq n] (ρ τ : Matrix n n ℂ)
    (hρ : IsSubNormalized ρ) (hτ : IsSubNormalized τ) :
    TomamichelThesis.Smooth.genFidelity ρ τ =
        TomamichelThesis.Smooth.genFidelity (hatExt ρ) (hatExt τ) ∧
      TomamichelThesis.Smooth.genFidelity (hatExt ρ) (hatExt τ) =
        TomamichelThesis.MinMax.traceNorm
            (TomamichelThesis.MinMax.msqrt ρ * TomamichelThesis.MinMax.msqrt τ) +
          Real.sqrt ((1 - ρ.trace.re) * (1 - τ.trace.re)) := by sorry

end TomamichelThesis.PurDist
