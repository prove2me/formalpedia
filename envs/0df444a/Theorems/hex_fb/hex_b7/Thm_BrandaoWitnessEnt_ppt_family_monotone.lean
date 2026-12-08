-- Prove2me | Theorems.hex_fb.hex_b7.Thm_BrandaoWitnessEnt_ppt_family_monotone
-- name    : BrandaoWitnessEnt.ppt_family_monotone
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:50:22.698483+00:00
-- url     : https://prove2.me/theorems/fbb79965-bca3-5971-89dd-5a074177e4fd
-- title:
--   PPT family monotone (pp. 4-5) — $A^\dagger WA$ is decomposable for product $A$, and $E^{PPT}_{n:m}$ is an entanglement monotone
-- statement:
--   (a) Let $A=A^1\otimes\cdots\otimes A^k$ be a product operator with $A^l:\mathbb C^{d_l}\to\mathbb C^{d'_l}$. If $W$ is decomposable on the output, $W=P+\sum_lQ_l^{T_l}$ with $P,Q_l\succeq0$, then so is $A^\dagger WA$ on the input.
--
--   (b) For every separability level $r$, every $n,m\ge0$, every density operator $\rho$ and every separable instrument (outcome probabilities $p_i$, conditional states $\rho'_i$), with $E^{PPT}_{n:m}$ the witnessed entanglement over the decomposable $r$-witnesses with $-nI\preceq W\preceq mI$:
--   $$\sum_ip_iE^{PPT}_{n:m}(\rho'_i)\le E^{PPT}_{n:m}(\rho).$$
--
--   Differences from the source:
--   - generalization: a LOCC protocol, with final states ρ′_i = A_iρA_i†/p_i (one product Kraus operator per outcome, Eq. (19)) → any separable instrument: finitely many outcomes, finitely many product Kraus operators A_ij = ⊗_l A^l_ij per outcome, any output dimensions d′, Σ A†A ⪯ I; reason: every LOCC protocol is a separable instrument, and the paper's proof itself works with product Kraus operators; the bound for all separable instruments contains the LOCC statement
--   - generalization: separability with respect to the fully separable states (r = 1) → every separability level r of Eq. (3) (witnesses positive on r-separable states); reason: r = 1 is the paper's statement; the paper defines the levels in Sec. II and uses them in Sec. IV (E^m)
--   - generalization: A_i = A^1_i ⊗ … ⊗ A^k_i acting on the same space → A^l : ℂ^{d_l} → ℂ^{d′_l}, any output dimensions; reason: square local operators are the case d′ = d
--   - encoding: min over W ∈ M → sInf of {Re Tr(Wρ) | W ∈ M}; reason: the value set is bounded below for these sets, so the infimum is the paper's minimum; Lean's sInf ∅ = 0 gives E = 0, as max{0, −min ∅} does
--   - encoding: ρ′_i defined for outcomes that occur → condState is the zero matrix when p_i = 0, and the sum runs over all outcomes; reason: an outcome with p_i = 0 has weight p_i = 0, so the sum is the paper's
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, PPT family monotone (pp. 4-5), p. 4

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **PPT family monotone** (pp. 4-5). (a) For every product operator `A = A¹ ⊗ … ⊗ A^k`, `A†WA`
is decomposable (Eq. (6)) whenever `W` is. (b) For every `n, m ≥ 0` and every separability level
`r`, `E^{PPT}_{n:m}` is an entanglement monotone in the sense of (18): for every density operator
`ρ` and every separable instrument, `Σ_i p_i E^{PPT}_{n:m}(ρ'_i) ≤ E^{PPT}_{n:m}(ρ)`. -/
theorem ppt_family_monotone :
    (∀ (k : ℕ) (d d' : Fin k → ℕ) (A : (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ)
      (W : Op d'), IsDecomposable W → IsDecomposable ((prodOp A)ᴴ * W * prodOp A)) ∧
    (∀ (k : ℕ) (d d' : Fin k → ℕ) (r : ℕ) (n m : ℝ), 0 ≤ n → 0 ≤ m →
      ∀ (ρ : Op d), IsDensity ρ → ∀ (N K : ℕ)
        (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ),
        IsSepInstrument A →
          ∑ i, outcomeProb A ρ i * EPPTnm r n m (condState A ρ i) ≤ EPPTnm r n m ρ) := by sorry

end BrandaoWitnessEnt
