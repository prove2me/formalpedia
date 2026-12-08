-- Prove2me | Theorems.hex_f0.hex_65.Thm_FebitNonlocal_corollary_F_6
-- name    : FebitNonlocal.corollary_F_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:30.684645+00:00
-- url     : https://prove2.me/theorems/f065afe4-01f2-5b34-8756-dae39350bcb7
-- title:
--   Corollary F.6 — $(\bigotimes_iT_i)|\zeta^c\rangle=e^{i\phi_l}|\zeta^a\rangle$ and $(\bigotimes_iT_i^\dagger)|\zeta^a\rangle=e^{-i\phi_l}|\zeta^c\rangle$ for the junk products
-- statement:
--   **Setting of Section F.** A fixed loop $1\to2\to\cdots\to N\to1$ of $N\ge3$ parties, phases $\varphi$ with $\sum_i\varphi_i\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$; an untrusted strategy in the partially self-tested form of [SBB23] on spaces $(S_{iR}\otimes J_{iR})\otimes(S_{iL}\otimes J_{iL})$, $S\cong\mathbb C^2$: sources $|\hat\psi_i\rangle=(|01\rangle_{S_{iL}S_{(i+1)R}}|\zeta^c_i\rangle+|10\rangle|\zeta^a_i\rangle)/\sqrt2$ (F.3) with unit junk states, projective measurements whose coarse-grained elements are $\hat\Pi^0=|00\rangle\langle00|\otimes1$, $\hat\Pi^2=|11\rangle\langle11|\otimes1$, $\hat\Pi^{1_+}+\hat\Pi^{1_-}=(|01\rangle\langle01|+|10\rangle\langle10|)\otimes1$ for every input (F.4), and reproducing the trusted distribution of Theorem B.2 (sources (B.15), measurements (B.7) with (B.17) for party $1$, (B.18) for the others). $\mathcal X_i,\mathcal Z_i$ are (F.14), $H^{\rm cond}_i$ is (F.21) with the junk supports (F.22).
--
--   **Statement.** For any unitaries $T_i$ as in Lemma F.5 (one for every party), $\big(\bigotimes_{i=1}^NT_i\big)|\zeta^c_1\cdots\zeta^c_N\rangle=e^{i\phi_l}|\zeta^a_1\cdots\zeta^a_N\rangle$ and $\big(\bigotimes_{i=1}^NT_i^\dagger\big)|\zeta^a_1\cdots\zeta^a_N\rangle=e^{-i\phi_l}|\zeta^c_1\cdots\zeta^c_N\rangle$ (F.26); the junk of $|\zeta_1\cdots\zeta_N\rangle$ is regrouped by party ($T_i$ acts on $J_{iL}\otimes J_{iR}$).
--
--   Differences from the source:
--   - reading: Lemma stated inside the proof of Theorem B.2 with its hypotheses implicit ("the conditional subspace", the [SBB23] form, the trusted probabilities used in Supplemental Material K) → explicit hypotheses: N ≥ 3, phases Σ φ ≡ ϕ_l, ϕ_l ∈ {0, π}, and `P.SectionFSetting φ` (unit junk states, PVMs, sources (F.3) and coarse-grained measurements (F.4) on the image spaces ℂ² ⊗ J, reproduction of the trusted distribution of Theorem B.2); reason: the paper's Section F context (pp. 30-34); "up to local isometries" in (F.3) is absorbed by writing the strategy on the image spaces; nothing is added
--   - reading: "Lemma F.5, together with maximal violation of one of the Bell inequalities" → for every family (T_i, T_i^{-1}) satisfying the conclusion of Lemma F.5; maximal violation is implied by the setting; reason: the corollary is about the T_i of Lemma F.5; T_i^† is T_i^{-1} on J^a_{iL} ⊗ J^a_{iR}
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Corollary F.6, p. 35

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Corollary F.6** (arXiv:2606.12363v1, p. 35). In the setting of Section F (see Lemma F.3),
for unitaries `Tᵢ` as in Lemma F.5 (for every party),
`(⊗ᵢ Tᵢ)|ζ^c_1 ⋯ ζ^c_N⟩ = e^{iϕ_l}|ζ^a_1 ⋯ ζ^a_N⟩` and
`(⊗ᵢ Tᵢ†)|ζ^a_1 ⋯ ζ^a_N⟩ = e^{−iϕ_l}|ζ^c_1 ⋯ ζ^c_N⟩` (F.26), the junk regrouped by party
(`Tᵢ` acts on `J_{iL} ⊗ J_{iR}`). -/
theorem corollary_F_6 (N : ℕ) (hN : 3 ≤ N) (φ : Fin N → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, ∑ i, φ i = ϕ + 2 * Real.pi * k)
    (P : PartialFormStrategy.{u} N) (hP : P.SectionFSetting φ)
    (T Tinv : ∀ i, L2 (P.JO i × P.JS (loopPerm N i)) →L[ℂ] L2 (P.JO i × P.JS (loopPerm N i)))
    (hT : ∀ i, P.IsXDecomp i (T i) (Tinv i)) :
    applyParties (Z := fun i => P.JO i × P.JS (loopPerm N i)) T (P.junkProd P.ζc) =
        Complex.exp (Complex.I * ϕ) • P.junkProd P.ζa ∧
      applyParties (Z := fun i => P.JO i × P.JS (loopPerm N i)) Tinv (P.junkProd P.ζa) =
        Complex.exp (-(Complex.I * ϕ)) • P.junkProd P.ζc := by sorry

end FebitNonlocal
