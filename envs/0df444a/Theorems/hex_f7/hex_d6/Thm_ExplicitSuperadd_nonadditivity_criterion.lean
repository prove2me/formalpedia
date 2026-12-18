-- Prove2me | Theorems.hex_f7.hex_d6.Thm_ExplicitSuperadd_nonadditivity_criterion
-- name    : ExplicitSuperadd.nonadditivity_criterion
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:32.946938+00:00
-- url     : https://prove2.me/theorems/f7d6ed28-2bac-5b5b-9405-6cca58f66cb2
-- title:
--   Nonadditivity criterion (Eqs. (19)-(22)): one- and two-copy bounds and $2H_{\min}(\Phi)>H_{\min}(\Phi^{\otimes2})$ when (22) holds
-- statement:
--   Let $q\ge1$, $Q=2^q$, $n=Q^2$, $k\ge2$, and let $U_I=\mathrm{ADD}_{B\to A}^{I-1}\mathrm{ADD}_{A\to B}\mathrm{ADD}_{B\to A}^{-(I-1)}$, $1\le I\le k$ (Eq. (18)), on $\mathbb C^Q\otimes\mathbb C^Q$. Fix $C_1>0$, $C_2>0$ (p. 3), $0<\gamma<1$, $\varepsilon>0$ and an integer $L\ge1$; let $F$ be the operator (14), $H=\sqrt\gamma(I_n+F)^{-1/2}$ (so $H^2=\gamma(I_n+F)^{-1}$), $\Phi=\Phi^{(k)}_{n,H}$, $C=C_2/(\sqrt{C_1}-\sqrt2)$ and $s=\gamma^2/(1+\varepsilon)^2$. Then
--
--   - (19) if $C_1>2$ (the hypothesis of Proposition 1), $H_{\min}(\Phi)\ge\log k-\log\big(1+\frac{C^2\gamma^2}{k}\big)$;
--   - (21) $H(\rho_{k,\gamma,\varepsilon})=2\log k-d_k(s)$ with $d_k(s)=\frac{[1+(k-1)s]\log[1+(k-1)s]}{k^2}+\frac{(k-1)(1-s)\log(1-s)}{k^2}$;
--   - (20) if $\operatorname{Tr}F\le n\varepsilon$, then $H_{\min}(\Phi^{\otimes2})\le H(\rho_{k,\gamma,\varepsilon})$;
--   - (22) if $C_1>2$, $\operatorname{Tr}F\le n\varepsilon$ and $d_k(s)>2\log\big(1+\frac{C^2\gamma^2}{k}\big)$, then $2H_{\min}(\Phi)>H_{\min}(\Phi^{\otimes2})$ (nonadditivity).
--
--   Here $\Phi^{\otimes2}=\Phi\otimes\Phi$ acts on entangled inputs.
--
--   Differences from the source:
--   - encoding: labels I = 1, …, k with exponent I − 1 (Eq. (18)) → labels i ∈ Fin k = {0, …, k−1} with exponent i, i.e. U = T_i with M = k; reason: same family, shifted index
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L} → a finsum over the set W_k; reason: W_k is finite, so the finsum is the ordinary finite sum
--   - encoding: H(ρ_{k,γ,ε}) for a density matrix with eigenvalues (31) → −∑ λ log λ over the list (31) (entRho); reason: the entropy depends only on the spectrum
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
--   - reading: "Assuming Tr F ≤ nε and applying Lemma 2, we get (20) … Thus nonadditivity happens when (22)" → (20) and (22) are stated under the hypothesis Tr F ≤ nε; (22) additionally assumes d_k(s) > 2 log(1 + C²γ²/k); reason: the overview derives (22) from (19) and (20), so it inherits the hypothesis of (20)
--   - reading: "Fix C₁, C₂ > 0" (p. 3) and "applying Lemma 1 and Proposition 1 gives (19) … with C = C₂/(√C₁ − √2)" → C₁ > 0 throughout; (19) and (22) assume C₁ > 2; reason: C₁ > 2 is the hypothesis of Proposition 1, which (19) and hence (22) invoke and without which C is undefined; (20) and (21) use only Lemma 2 and hold for every C₁ > 0
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Overview of the proof, Eqs. (19)-(22), p. 4 (PDF 4)

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Nonadditivity criterion (Overview of the proof, Eqs. (19)-(22)), arXiv:2609.26743v2, p. 4.
Let `q ≥ 1`, `Q = 2^q`, `n = Q²`, `k ≥ 2`, and let `U_I = ADD_{B→A}^{I−1} ADD_{A→B} ADD_{B→A}^{−(I−1)}`,
`1 ≤ I ≤ k` (18), on `ℂ^Q ⊗ ℂ^Q`. Fix `C₁ > 0`, `C₂ > 0` (p. 3), `0 < γ < 1`, `ε > 0`, an integer `L ≥ 1`;
`F` as in (14), `H² = γ(I_n + F)^{-1}`, `Φ = Φ^{(k)}_{n,H}`, `C = C₂/(√C₁ − √2)`, `s = γ²/(1+ε)²`.
Then (19) if `C₁ > 2` (the hypothesis of Proposition 1), `Hmin(Φ) ≥ log k − log(1 + C²γ²/k)`; (21) `H(ρ_{k,γ,ε}) = 2 log k − d_k(s)`; (20) if
`Tr F ≤ nε` then `Hmin(Φ^{⊗2}) ≤ H(ρ_{k,γ,ε})`; and (22) if moreover `C₁ > 2` and
`d_k(s) > 2 log(1 + C²γ²/k)`, then `2 Hmin(Φ) > Hmin(Φ^{⊗2})`. -/
theorem nonadditivity_criterion (q k L : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) (hL : 1 ≤ L)
    (C1 C2 γ ε : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) :
    (2 < C1 →
      Real.log k - Real.log (1 + (C2 / (Real.sqrt C1 - Real.sqrt 2)) ^ 2 * γ ^ 2 / (k : ℝ)) ≤
        hmin (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) ∧
    entRho k (sPar γ ε) = 2 * Real.log k - dk k (sPar γ ε) ∧
    ((Fop (Tadd (2 ^ q) k) C1 C2 L).trace.re ≤ ((2 : ℝ) ^ q) ^ 2 * ε →
      hmin (QFairEx.kronMap (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))
          (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) ≤
        entRho k (sPar γ ε)) ∧
    (2 < C1 → (Fop (Tadd (2 ^ q) k) C1 C2 L).trace.re ≤ ((2 : ℝ) ^ q) ^ 2 * ε →
      2 * Real.log (1 + (C2 / (Real.sqrt C1 - Real.sqrt 2)) ^ 2 * γ ^ 2 / (k : ℝ)) <
        dk k (sPar γ ε) →
      hmin (QFairEx.kronMap (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))
          (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) <
        2 * hmin (chanPhi (Tadd (2 ^ q) k) (Hop γ (Fop (Tadd (2 ^ q) k) C1 C2 L)))) := by sorry

end ExplicitSuperadd
