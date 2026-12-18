-- Prove2me | Theorems.hex_ea.hex_71.Thm_ThermalMPSChain_lemma_9_1
-- name    : ThermalMPSChain.lemma_9_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:52:18.187867+00:00
-- url     : https://prove2.me/theorems/ea71edcd-9101-513d-9be4-4b079e296a21
-- title:
--   Lemma 9.1 — closed form F_ℓ = X^(ℓ) − X^(ℓ−1), X^(ℓ) = e^{β(H_[1,ℓ]−H₁)}M⁻¹e^{−βH_[1,ℓ]}, X^(m) = I
-- statement:
--   Let $H,\beta\ge1/2,0<\gamma<1,c_\gamma,m=\lceil\exp(2c_\gamma\beta)\rceil$ and $M$ be as in Lemma 8.6, and let $F_\ell$ be the quasilocal terms of Lemmas 8.4 and 8.6. With $H_{[1,\ell]}=\sum_{j=1}^{\ell-K+1}H_j$ and $X^{(\ell)}=e^{\beta(H_{[1,\ell]}-H_1)}M^{-1}e^{-\beta H_{[1,\ell]}}$: $X^{(m)}=I$, and for every $m<\ell\le n$,
--   $$F_\ell=X^{(\ell)}-X^{(\ell-1)}\otimes I.$$
--
--   Differences from the source:
--   - encoding: X^(ℓ−1) ⊗ I → X^(ℓ−1) as an operator on the whole chain; reason: X^(ℓ−1) is supported in [ℓ−1]; the identity extension is the same operator on the chain
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 9.1, p. 25 (PDF p. 27)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 9.1 (Closed form of the quasilocal terms).** arXiv:2602.13386v2, Lemma 9.1, p. 25.

Let `H`, `β ≥ 1/2`, `0 < γ < 1`, `c_γ = K(5 + log(1/γ))`, `m = ⌈exp(2 c_γ β)⌉` and `M` be as in
Lemma 8.6, and let `F_ℓ` be the quasilocal terms of Lemmas 8.4 and 8.6 (`quasiTerm`). With
`H_{[1,ℓ]} = ∑_{j=1}^{ℓ-K+1} H_j` and `X^{(ℓ)} = e^{β(H_{[1,ℓ]} - H₁)} M^{-1} e^{-βH_{[1,ℓ]}}`:
`X^{(m)} = I`, and `F_ℓ = X^{(ℓ)} - X^{(ℓ-1)} ⊗ I` for every `m < ℓ ≤ n`.

**Formalization Note.** `X^{(ℓ-1)}` is supported in `[ℓ-1]` and is written as an operator on the
whole chain, so `X^{(ℓ-1)} ⊗ I` is `X^{(ℓ-1)}`. -/
theorem lemma_9_1 (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    expNeg (-β) (H.hamPrefix ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ -
          H.hamFirst) *
        (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
        expNeg β (H.hamPrefix ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊) = 1 ∧
    ∀ ℓ ∈ Finset.Icc (⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ + 1) n,
      H.quasiTerm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ ℓ =
        expNeg (-β) (H.hamPrefix ℓ - H.hamFirst) *
            (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
            expNeg β (H.hamPrefix ℓ) -
          expNeg (-β) (H.hamPrefix (ℓ - 1) - H.hamFirst) *
            (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
            expNeg β (H.hamPrefix (ℓ - 1)) := by sorry

end ThermalMPSChain
