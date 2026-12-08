-- Prove2me | Theorems.hex_e2.hex_9f.Thm_ShirokovInputDim_holevo_output_dimension
-- name    : ShirokovInputDim.holevo_output_dimension
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:08.450786+00:00
-- url     : https://prove2.me/theorems/e29fe7cb-65c4-5d99-8d18-52381b42f67f
-- title:
--   Output-dimension Holevo bound (p. 8) — $|\chi_\Phi-\chi_\Psi|\le\varepsilon\log\min\{d_B,m\}+2g(\varepsilon)$
-- statement:
--   Let $\Phi,\Psi$ be channels from an arbitrary separable system $A$ to a finite-dimensional system $B$, with $d_B=\dim H_B$. Let $\{p_i,\rho_i\}$ and $\{q_i,\sigma_i\}$ be ensembles of $m$ states in $\mathfrak S(H_A)$. Put
--   $$\varepsilon=\tfrac12\sum_{i=1}^m\|p_i\rho_i-q_i\sigma_i\|_1+\|\Phi-\Psi\|,$$
--   where $\|\Phi-\Psi\|$ is the operator norm of $\Phi-\Psi:\mathfrak T(H_A)\to\mathfrak T(H_B)$ for the trace norm, and $g(\varepsilon)=(1+\varepsilon)h_2\big(\tfrac{\varepsilon}{1+\varepsilon}\big)$. Then both output Holevo quantities are finite and
--   $$|\chi_\Phi(\{p_i,\rho_i\})-\chi_\Psi(\{q_i,\sigma_i\})|\le\varepsilon\log\min\{d_B,m\}+2g(\varepsilon).$$
--
--   Differences from the source:
--   - encoding: separable (finite- or infinite-dimensional) Hilbert spaces H, states S(H), trace norm, completed tensor products, channels (CPTP maps T(H_A) → T(H_B)) → ℓ²(I) for a countable basis-label type I (product labels for tensor products), coefficient arrays, the published nuclear trace class, states and CPTP channels (Dependency50.P33, Frontier18.P01); reason: every separable Hilbert space has a countable orthonormal basis; the same objects and values; footnote 1's infinite-dimensional systems are included, finite ones as well
--   - encoding: ensembles consisting of m states → ℕ-labelled ensembles with zero weight beyond label m − 1 (AtMostLabels m), both on the same labels; reason: the sum over i = 1..m is the sum over these labels; m ≥ 1 is automatic since the weights sum to 1
--   - encoding: |χ_Φ − χ_Ψ| for [0, ∞]-valued Holevo quantities → finiteness of both as conclusions, then the bound on their toReal; reason: for finite B the values are ≤ log d_B; the printed difference presupposes finite values
--   - encoding: log of unspecified base → natural logarithm (Real.log), entropies in nats; reason: every term of every bound scales by the same factor under a change of base
-- source:
--   M. E. Shirokov, Continuity bounds for information characteristics of quantum channels depending on input dimension, arXiv:1604.00568v1, Output-dimension Holevo bound (p. 8), p. 8

import Mathlib
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_3d.hex_d2.Def_QAlgorithms_Papers_Independent_Claimed50_P39
import Definitions.hex_19.hex_fb.Def_QAlgorithms_Papers_Independent_Renew46_P08
import Definitions.hex_13.hex_76.Def_QAlgorithms_Papers_Independent_Intakenext100_P02
import Definitions.hex_d3.hex_a6.Def_ShirokovInputDim_Distances

open scoped ENNReal

namespace ShirokovInputDim

open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel CountableStateEnsemble)
open QAlgorithms.Papers.Independent.Claimed50.P39 (g)
open QAlgorithms.Papers.Independent.Renew46.P08 (distance0 AtMostLabels)
open QAlgorithms.Papers.Independent.Intakenext100.P02 (countableOutputHolevo)

/-- Output-dimension Holevo bound (arXiv:1604.00568v1, p. 8). Let `Φ, Ψ` be channels from an
arbitrary separable system `A` to a finite-dimensional system `B` (`d_B = dim H_B`), and let
`{pᵢ, ρᵢ}`, `{qᵢ, σᵢ}` be ensembles consisting of `m ≥ 1` states (labels `0, …, m − 1`). With
`ε = ½ Σᵢ ‖pᵢρᵢ − qᵢσᵢ‖₁ + ‖Φ − Ψ‖`, `‖·‖` the operator norm of `Φ − Ψ : T(H_A) → T(H_B)`
(footnote 3), and `g(ε) = (1 + ε) h₂(ε/(1 + ε)) = (1 + ε) log(1 + ε) − ε log ε`, both output Holevo
quantities are finite and
`|χ_Φ({pᵢ, ρᵢ}) − χ_Ψ({qᵢ, σᵢ})| ≤ ε log min{d_B, m} + 2g(ε)`. -/
theorem holevo_output_dimension {A B : Type} [Countable A] [Finite B] (Φ Ψ : Channel A B)
    (m : ℕ) (e f : CountableStateEnsemble A) (he : AtMostLabels m e) (hf : AtMostLabels m f) :
    let ε := (distance0 e f).toReal + (traceNormOpDist Φ.val Ψ.val).toReal
    countableOutputHolevo Φ.val e < ⊤ ∧ countableOutputHolevo Ψ.val f < ⊤ ∧
      |(countableOutputHolevo Φ.val e).toReal - (countableOutputHolevo Ψ.val f).toReal| ≤
        ε * Real.log (min (Nat.card B) m : ℕ) + 2 * g ε := by sorry

end ShirokovInputDim
