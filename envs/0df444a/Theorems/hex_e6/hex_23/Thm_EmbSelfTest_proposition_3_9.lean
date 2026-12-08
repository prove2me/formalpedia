-- Prove2me | Theorems.hex_e6.hex_23.Thm_EmbSelfTest_proposition_3_9
-- name    : EmbSelfTest.proposition_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:45.349847+00:00
-- url     : https://prove2.me/theorems/e623c764-90df-50fe-9856-48bfe8756dfb
-- title:
--   Proposition 3.9 — ω_qc(G_emb) = 25/48 + 1/√17 and quantum advantage
-- statement:
--   The game $G_{emb}$ has quantum advantage, $\omega_c(G_{emb})<\omega_{qc}(G_{emb})$, with
--   $$\omega_{qc}(G_{emb})=\tfrac13\big(\omega_{qc}(G_F)+\omega_{qc}(G_{tCHSH}(1/\sqrt2))+1\big)=\tfrac3{16}+\tfrac1{\sqrt{17}}+\tfrac13=\tfrac{25}{48}+\tfrac1{\sqrt{17}}.$$
--
--   Differences from the source:
--   - reading: 'has quantum advantage' → ω_c(G_emb) < ω_qc(G_emb), ω_c the maximum over deterministic classical strategies; reason: not defined in the paper; Proposition 3.2 uses it as ω_qc(G_F) = 9/16 > 1/2 = ω_c(G_F)
--   - encoding: ω_qc(G) = supremum of the expected score over commuting operator strategies; optimal = attaining ω_qc → qcValue G = sSup of score G S.corr over models S in universe u; S.IsOptimal G :⇔ score G S.corr = qcValue G; reason: same supremum; the set is nonempty and bounded for the games used
--   - encoding: score of G_emb on question pairs of probability 0 (unspecified) → 0; reason: such pairs do not enter any expected score
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Proposition 3.9, p. 16

import Mathlib
import Definitions.hex_f6.hex_c5.Def_EmbSelfTest_Models
import Definitions.hex_d2.hex_2a.Def_EmbSelfTest_EmbGame

namespace EmbSelfTest

universe u

/-- Proposition 3.9 (arXiv:2609.38083v2, p. 16). The game `G_emb` has quantum advantage
(`ω_c(G_emb) < ω_qc(G_emb)`) with
`ω_qc(G_emb) = (1/3)(ω_qc(G_F) + ω_qc(G_tCHSH(1/√2)) + 1) = 25/48 + 1/√17`. -/
theorem proposition_3_9 :
    qcValue.{u} embGame = (1 / 3) * (qcValue.{u} feigeGame + qcValue.{u} tchshHalf + 1) ∧
    qcValue.{u} embGame = 25 / 48 + 1 / Real.sqrt 17 ∧
    classicalValue embGame < qcValue.{u} embGame := by sorry

end EmbSelfTest
