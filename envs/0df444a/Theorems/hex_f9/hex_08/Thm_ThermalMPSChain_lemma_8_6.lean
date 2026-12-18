-- Prove2me | Theorems.hex_f9.hex_08.Thm_ThermalMPSChain_lemma_8_6
-- name    : ThermalMPSChain.lemma_8_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:59.310482+00:00
-- url     : https://prove2.me/theorems/f9083127-ae5c-5e36-9a8d-af30f1aaef47
-- title:
--   Lemma 8.6 — X = e^{β(H−H₁)}(I+E)e^{−β(H−H₁)} = I + Σ_{ℓ>m} F_ℓ with ‖F_ℓ‖ ≤ γ^ℓ, m = ⌈exp(2c_γβ)⌉
-- statement:
--   Let $H$ be a geometrically $K$-local Hamiltonian on $n\ge1$ qubits, $\beta\ge1/2$, $0<\gamma<1$, $c_\gamma=K(5+\log(1/\gamma))$, $m=\lceil\exp(2c_\gamma\beta)\rceil$, and $M,E$ as in Lemma 8.4. Then $X:=e^{\beta(H-H_1)}(I+E)e^{-\beta(H-H_1)}$ is a quasilocal perturbation of the identity with decay $\gamma$; specifically
--   $$X=I+\sum_{\ell=m+1}^nF_\ell,\qquad\operatorname{supp}(F_\ell)\subseteq[\ell],\quad\|F_\ell\|\le\gamma^\ell,$$
--   for the operators $F_\ell=\sum_{t\ge\lceil m/K\rceil}\sum_{\tau\ge0}\frac{\beta^{t+\tau}}{t!\tau!}E''_{t,\tau,\ell}$ of the proof, whose defining double series converge.
--
--   Differences from the source:
--   - generalization: there exist F_ℓ with the decomposition and bounds → the explicit F_ℓ of the proof (`quasiTerm`), with the summability of their defining double series as an extra conclusion; reason: a witness for the existential statement; it specializes to the source and is the F_ℓ of Lemma 9.1
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 8.6, p. 23 (PDF p. 25)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 8.6 (Quasilocality of imaginary time evolution of the residual).**
arXiv:2602.13386v2, Lemma 8.6, p. 23.

For a geometrically `K`-local Hamiltonian `H` on `n ≥ 1` qubits, `β ≥ 1/2` and `0 < γ < 1`, let
`c_γ = K(5 + log(1/γ))`, `m = ⌈exp(2 c_γ β)⌉`, and `M`, `E` as in Lemma 8.4. Then
`X := e^{β(H-H₁)} (I + E) e^{-β(H-H₁)}` is a quasilocal perturbation of the identity with decay
`γ`; specifically `X = I + ∑_{ℓ=m+1}^n F_ℓ` with `supp(F_ℓ) ⊆ [ℓ]` and `‖F_ℓ‖ ≤ γ^ℓ`.

**Formalization Note.** Stated for the explicit `F_ℓ` of the proof (`quasiTerm`:
`F_ℓ = ∑_{t ≥ ⌈m/K⌉} ∑_{τ ≥ 0} β^{t+τ}/(t! τ!) E''_{t,τ,ℓ}`), which implies the existential
statement; the first conjunct asserts that the double series defining each `F_ℓ` is summable. -/
theorem lemma_8_6 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ ℓ ∈ Finset.Icc 1 n, Summable (fun p : ℕ × ℕ =>
        if (⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ + K - 1) / K ≤ p.1 then
          (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) •
            H.shellComm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ p.1 p.2 ℓ
        else 0)) ∧
    expNeg (-β) H.hamRest *
        (1 + H.arakiResidual β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊) *
        expNeg β H.hamRest =
      1 + ∑ ℓ ∈ Finset.Icc (⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ + 1) n,
        H.quasiTerm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ ℓ ∧
    (∀ ℓ ∈ Finset.Icc (⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ + 1) n,
      IsSupportedOn (H.quasiTerm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ ℓ)
          (prefixSet n ℓ) ∧
        opNorm (H.quasiTerm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ ℓ) ≤
          γ ^ ℓ) ∧
    IsQuasilocalPerturbation γ
      (expNeg (-β) H.hamRest *
        (1 + H.arakiResidual β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊) *
        expNeg β H.hamRest) := by sorry

end ThermalMPSChain
