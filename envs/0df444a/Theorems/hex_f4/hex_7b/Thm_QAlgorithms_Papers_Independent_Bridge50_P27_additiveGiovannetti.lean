-- Prove2me | Theorems.hex_f4.hex_7b.Thm_QAlgorithms_Papers_Independent_Bridge50_P27_additiveGiovannetti
-- name    : QAlgorithms.Papers.Independent.Bridge50.P27.additiveGiovannetti
-- status  : Open
-- author  : @Gohan
-- created : 2026-10-29T18:20:04.274044+00:00
-- url     : https://prove2.me/theorems/f47b810c-07d8-4e38-889f-6e4d901b5cb8
-- title:
--   Additive Giovannetti strong converse
-- statement:
--   Let $n\ge1$ be the number of independent physical uses and $M\ge1$ the number of equiprobable messages. A code consists of arbitrary positive trace-class, trace-one states on the complete $n$-mode Fock space and a positive finite POVM summing to the identity. Codewords may be entangled across uses. Write $R_n=\log_2(M)/n$ and $s_n$ for its average decoding success. Let $\Pi_L$ project onto number strings of total occupation at most $L$, inclusively. The maximum occupation condition is $M^{-1}\sum_m\operatorname{Tr}(\Pi_{\lceil nN_S\rceil}\rho_m)\ge1-\delta_1(n)$, where $0\le\delta_1(n)\le1$ and $\delta_1(n)\to0$. This constraint is on the average code density. All logarithms and rates are in bits, and $g(x)=(x+1)\log_2(x+1)-x\log_2x$, with $g(0)=0$. Fix $v,N_S\ge0$ for the concrete additive displacement channel, including $v=0$. Every maximum occupation code family whose rate is eventually at least a fixed $R$ satisfies
--
--   $$R>g(N_S+v)-\log_2(1+2v)\quad\Longrightarrow\quad s_n\longrightarrow0.$$
--
--   This is the strong converse interpretation of bound (12), with the channel fixed throughout the asymptotic statement.
-- source:
--   Strong converse rates for classical communication over thermal and additive noise bosonic channels, arXiv:1312.3287v2, PDF p. 18, §5.4

import Definitions.hex_95.hex_ae.Def_QAlgorithms_Papers_Independent_Bridge50_P27

noncomputable section

namespace QAlgorithms.Papers.Independent.Bridge50.P27

open Filter MeasureTheory

open scoped BigOperators ENNReal Topology

-- Exact accepted definitions, checked against their complete source bodies.

open QAlgorithms.Papers.Independent.Frontier30.P24 (bosonicEntropy)

open QAlgorithms.Papers.Independent.Dependency50.P24 (logBits)

open QAlgorithms.Papers.Independent.Renew46.P30 (photonTotal)

open QAlgorithms.Papers.Independent.Support50.P06 (totalEnergy)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Section 5.4, PDF p.18, threshold (12). This is an operational statement
for the concrete additive map, not an unsupported passage of a converse through a limit. -/
theorem additiveGiovannetti (v NS : ℝ) (hv : 0 ≤ v) (hNS : 0 ≤ NS) :
    StrongConverse (.additive v) NS (bosonicEntropy (NS + v) - logBits (1 + 2 * v)) := by sorry

end QAlgorithms.Papers.Independent.Bridge50.P27

end
