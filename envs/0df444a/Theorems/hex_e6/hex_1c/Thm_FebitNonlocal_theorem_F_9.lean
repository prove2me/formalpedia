-- Prove2me | Theorems.hex_e6.hex_1c.Thm_FebitNonlocal_theorem_F_9
-- name    : FebitNonlocal.theorem_F_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:43.690277+00:00
-- url     : https://prove2.me/theorems/e61c78a3-15f4-508c-8063-c96d3ad8bda7
-- title:
--   Theorem F.9 (corrected: local isometries of S ⊗ J into itself) — full self-testing of a fixed two-party loop under the structural assumptions (F.38), (F.41), (F.42), (F.44)
-- statement:
--   Consider the two-party loop $1\to2\to1$ with phases $\varphi_1+\varphi_2\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$ (F.34), the trusted strategy (F.33) with measurements (B.7), coefficients (B.17) for party $1$ and (B.18) for party $2$. Let an untrusted strategy with projective measurements produce, for every input, the same conditional distribution as the trusted one on the event that both outputs are in $\{1_\pm\}$ (an event of positive probability), and assume:
--
--   - after post-selection the sources have the partially self-tested form $|\hat\psi_i\rangle_{iL,(i+1)R}=\tfrac1{\sqrt2}(|01\rangle_{S_{iL}S_{(i+1)R}}|\zeta^c_i\rangle+|10\rangle|\zeta^a_i\rangle)$ (F.38) with unit junk states, the strategy written on the image spaces of the local isometries;
--   - with $\mathcal X_i,\mathcal Z_i$ of (F.39), on $H^{\rm cond}_i=\operatorname{span}\{|10\rangle\}\otimes J^c_{iR}\otimes J^c_{iL}\oplus\operatorname{span}\{|01\rangle\}\otimes J^a_{iR}\otimes J^a_{iL}$ (F.40): $\mathcal Z_i=Z_{S_i}\otimes1$ (F.41) and $\mathcal X_i=\tfrac{X+iY}2\otimes T_i+\tfrac{X-iY}2\otimes T_i^\dagger$ (F.42), (F.43), with $T_i$ a unitary from $J^c_{iL}\otimes J^c_{iR}$ onto $J^a_{iL}\otimes J^a_{iR}$;
--   - $T_i(|\zeta^c_{i-1}\rangle|\zeta^c_i\rangle)=(T^{(L)}_i\otimes T^{(R)}_i)(|\zeta^c_{i-1}\rangle|\zeta^c_i\rangle)$ (F.44) with unitaries $T^{(L)}_i:J^c_{iL}\to J^a_{iL}$, $T^{(R)}_i:J^c_{iR}\to J^a_{iR}$ on the junk supports.
--
--   Then there are local isometries $U_{iR}$ of $S_{iR}\otimes J_{iR}$ and $U_{iL}$ of $S_{iL}\otimes J_{iL}$ into themselves (unitaries whenever the junk spaces are finite-dimensional), unit vectors $|\zeta_i\rangle$ and phases with $U_{iL}U_{(i+1)R}|\hat\psi_i\rangle=\tfrac1{\sqrt2}(|01\rangle+e^{i\hat\varphi_i}|10\rangle)_{S_{iL}S_{(i+1)R}}\otimes|\zeta_i\rangle_{J_{iL}J_{(i+1)R}}$ (F.45), $\hat\varphi_1+\hat\varphi_2\equiv\phi_l\pmod{2\pi}$ (F.46), and, with $U_i:=U_{iR}U_{iL}$, $U_i\mathcal Z_iU_i^\dagger=Z_{S_i}\otimes1$ and $U_i\mathcal X_iU_i^\dagger=X_{S_i}\otimes1$ on $H^{\rm cond}_i$, i.e. $U_i\mathcal Z_iv=(Z_{S_i}\otimes1)U_iv$, $U_i\mathcal X_iv=(X_{S_i}\otimes1)U_iv$ for $v\in H^{\rm cond}_i$ (F.47).
--
--   Differences from the source:
--   - correction: "there exist local unitaries U_{iR} and U_{iL}, acting on S_{iR} ⊗ J_{iR} and S_{iL} ⊗ J_{iL}" → linear isometries U_{iR}, U_{iL} of S_{iR} ⊗ J_{iR}, S_{iL} ⊗ J_{iL} into themselves (in finite dimension these are exactly the unitaries); reason: the printed claim fails for infinite-dimensional junk: take the trusted N = 2 strategy (ϕ_l = 0) and on party 1's own junk J_{1L} = ℓ²(ℕ) put ζ^c_1 = Σ_n λ_n e_n ⊗ e_n (all λ_n > 0), ζ^a_1 = (S ⊗ 1)ζ^c_1 with S the unilateral shift, i.e. the trusted strategy carried by the isometry |1⟩⊗b ↦ |1⟩⊗Sb on S_{1L} ⊗ J_{1L}; then (F.38)-(F.44) hold with T_1 = T^{(L)}_1 = S (unitary from J^c_{1L} = ℓ² onto J^a_{1L} = ran S) and the distribution is the trusted one, but (F.41)-(F.47) force U_{1L} to map |0⟩⊗J^c_{1L} onto |0⟩⊗K and |1⟩⊗J^a_{1L} onto |1⟩⊗K for one subspace K, so a unitary would need codim J^c_{1L} + codim J^a_{1L} = 1 to equal 2·codim K; the paper's own construction (F.29) extends T^{(L)}, T^{(R)} from the supports and is an isometry. Excluded: nothing; every finite-dimensional instance keeps the printed (unitary) conclusion (see DISPROOF.md)
--   - reading: (F.38) "up to local isometries" → the strategy is written on the image spaces ℂ² ⊗ J_{iL}, ℂ² ⊗ J_{(i+1)R} (`PartialFormStrategy 2`), sources exactly of the form (F.38); reason: the hypotheses (F.41)-(F.44) are stated on these image spaces in the paper itself
--   - reading: "producing the same conditional distribution for the two-party loop" → for every input: the event "both outputs in {1±}" has positive probability and P̂(1_s | event, x) = P_trusted(1_s | event, x) for all s; reason: the conditional distribution is the ratio; positivity makes it defined
--   - reading: (F.47) U_i 𝒵_i U_i† = Z_S ⊗ 1, U_i 𝒳_i U_i† = X_S ⊗ 1 → U_i 𝒵_i v = (Z_S ⊗ 1) U_i v and U_i 𝒳_i v = (X_S ⊗ 1) U_i v for v ∈ H^cond_i; reason: 𝒳_i, 𝒵_i are hypothesised only on H^cond_i (F.41)-(F.42)
--   - reading: phase on |10⟩ in (F.45) (on |01⟩ in the proof's (F.30)); φ̂_1 + φ̂_2 = ϕ_l → phase on |10⟩, sum modulo 2π; reason: equivalent by φ̂ ↦ −φ̂ with the global phase absorbed into ζ_i; ϕ_l = −ϕ_l mod 2π
--   - encoding: unitaries T_i, T^{(L)}_i, T^{(R)}_i between closed subspaces and their adjoints → pairs (T, Tinv) of bounded operators with `UnitaryBetween`; T† = Tinv on the target subspace; T^{(R)} indexed by the source whose half is received; reason: only the restrictions to these subspaces enter
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Theorem F.9, pp. 37-38

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Theorem F.9** (full self-testing for a fixed two-party loop under extra structural
assumptions; arXiv:2606.12363v1, pp. 37-38; corrected: local isometries). Two-party loop
(`loopPerm 2`), phases with `φ₁ + φ₂ ≡ ϕ_l (mod 2π)`, `ϕ_l ∈ {0, π}`, trusted strategy (F.33)-(F.34) with (B.17) for party `1`
and (B.18) for party `2`. Let `P` be an untrusted strategy whose sources have the partially
self-tested form (F.38) (on the image spaces of the local isometries), with projective
measurements, producing the same conditional distribution as the trusted strategy on the event
that both outputs are in `{1₊, 1₋}` (of positive probability). Assume, on `H^cond_i` (F.40):
`𝒵ᵢ = Z_{Sᵢ} ⊗ 1` (F.41); `𝒳ᵢ = (X+iY)/2 ⊗ Tᵢ + (X−iY)/2 ⊗ Tᵢ†` (F.42) with `Tᵢ` unitary from
`J^c_{iL} ⊗ J^c_{iR}` onto `J^a_{iL} ⊗ J^a_{iR}`; and `Tᵢ|ζ^c_{i−1}⟩|ζ^c_i⟩ =
(T^{(L)}_i ⊗ T^{(R)}_i)|ζ^c_{i−1}⟩|ζ^c_i⟩` (F.44) with unitaries on the junk supports. Then there
are local isometries `U_{iL}` of `S_{iL} ⊗ J_{iL}` and `U_{(i+1)R}` of `S_{(i+1)R} ⊗ J_{(i+1)R}` into
themselves (unitaries when the junk spaces are finite-dimensional; corrected from "unitaries", which
fails for infinite-dimensional junk), unit
`ζᵢ` and phases with `U_{iL}U_{(i+1)R}|ψ̂ᵢ⟩ = (|01⟩ + e^{iφ̂ᵢ}|10⟩)/√2 ⊗ |ζᵢ⟩` (F.45),
`φ̂₁ + φ̂₂ ≡ ϕ_l (mod 2π)` (F.46), and `Uᵢ𝒵ᵢUᵢ† = Z_{Sᵢ} ⊗ 1`, `Uᵢ𝒳ᵢUᵢ† = X_{Sᵢ} ⊗ 1` on
`H^cond_i` (F.47), `Uᵢ = U_{iR}U_{iL}`, i.e. `Uᵢ𝒵ᵢ = (Z_{Sᵢ} ⊗ 1)Uᵢ`, `Uᵢ𝒳ᵢ = (X_{Sᵢ} ⊗ 1)Uᵢ`. -/
theorem theorem_F_9 (φ : Fin 2 → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, φ 0 + φ 1 = ϕ + 2 * Real.pi * k)
    (P : PartialFormStrategy.{u} 2)
    (hunit : ∀ θ, ‖P.ζc θ‖ = 1 ∧ ‖P.ζa θ‖ = 1)
    (hvalid : P.toStrategy.IsValid)
    (hcond : ∀ x : Fin 2 → Fin 2,
      0 < oneEventOn (P.toStrategy.prob (loopPerm 2)) Finset.univ x ∧
      ∀ s : Fin 2 → Bool,
        oneOutcomeOn (P.toStrategy.prob (loopPerm 2)) Finset.univ s x /
            oneEventOn (P.toStrategy.prob (loopPerm 2)) Finset.univ x =
          oneOutcomeOn ((qubitStrategy φ (paperCoeffs 2)).prob (loopPerm 2)) Finset.univ s x /
            oneEventOn ((qubitStrategy φ (paperCoeffs 2)).prob (loopPerm 2)) Finset.univ x)
    (hZ : ∀ i, ∀ v ∈ P.Hcond i, ⇑(P.Z i v) = ZS ⇑v)
    (T Tinv : ∀ i, L2 (P.JO i × P.JS (loopPerm 2 i)) →L[ℂ] L2 (P.JO i × P.JS (loopPerm 2 i)))
    (hX : ∀ i, P.IsXDecomp i (T i) (Tinv i))
    (TL TLinv : ∀ i, L2 (P.JO i) →L[ℂ] L2 (P.JO i))
    (TR TRinv : ∀ θ, L2 (P.JS θ) →L[ℂ] L2 (P.JS θ))
    (hTL : ∀ i, UnitaryBetween (TL i) (TLinv i) (P.JcL i) (P.JaL i))
    (hTR : ∀ θ, UnitaryBetween (TR θ) (TRinv θ) (P.JcR θ) (P.JaR θ))
    (hfact : ∀ i, P.midApply i (fun g => ⇑(T i (toL2 g))) (P.pairVec P.ζc i) =
      P.midApply i (tensorApply (TL i) (TR (loopPerm 2 i))) (P.pairVec P.ζc i)) :
    ∃ (UO : ∀ θ, L2 (Fin 2 × P.JO θ) →ₗᵢ[ℂ] L2 (Fin 2 × P.JO θ))
      (US : ∀ θ, L2 (Fin 2 × P.JS θ) →ₗᵢ[ℂ] L2 (Fin 2 × P.JS θ))
      (ζ : ∀ θ, L2 (P.JO θ × P.JS θ)) (φhat : Fin 2 → ℝ),
      (∀ θ, ‖ζ θ‖ = 1) ∧
      (∃ k : ℤ, φhat 0 + φhat 1 = ϕ + 2 * Real.pi * k) ∧
      (∀ θ, tensorApply ((UO θ).toContinuousLinearMap)
          ((US θ).toContinuousLinearMap) (partialSource ⇑(P.ζc θ) ⇑(P.ζa θ)) =
        bellJunk (φhat θ) ⇑(ζ θ)) ∧
      ∀ i, ∀ v ∈ P.Hcond i,
        let U := tensorApply ((US (loopPerm 2 i)).toContinuousLinearMap)
          ((UO i).toContinuousLinearMap)
        U ⇑(P.Z i v) = ZS (U ⇑v) ∧ U ⇑(P.X i v) = XS (U ⇑v) := by sorry

end FebitNonlocal
