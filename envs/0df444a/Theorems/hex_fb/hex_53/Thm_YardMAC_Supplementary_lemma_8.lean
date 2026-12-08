-- Prove2me | Theorems.hex_fb.hex_53.Thm_YardMAC_Supplementary_lemma_8
-- name    : YardMAC.Supplementary.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:36.816972+00:00
-- url     : https://prove2.me/theorems/fb5333a4-f3a8-543f-9ed4-c1c782335f5c
-- title:
--   Lemma 8 — joint subadditivity of conditional entropy $H(AB|CD)\le H(A|C)+H(B|D)$
-- statement:
--   Let $A,B,C,D$ be finite-dimensional quantum systems and $\rho$ any state (density matrix) on $ABCD$. With conditional entropies $H(X|Y)=H(XY)-H(Y)$ of the corresponding marginals (von Neumann entropies in bits),
--   $$H(AB|CD)\;\le\;H(A|C)+H(B|D).\qquad(6.16)$$
--   Here $H(AB|CD)=H(ABCD)-H(CD)$ is computed from $\rho$, $H(A|C)=H(AC)-H(C)$ from $\rho_{AC}=\operatorname{Tr}_{BD}\rho$, and $H(B|D)=H(BD)-H(D)$ from $\rho_{BD}=\operatorname{Tr}_{AC}\rho$.
--
--   Equivalently, $I_c(A\rangle C)+I_c(B\rangle D)\le I_c(AB\rangle CD)$ (6.17).
--
--   Differences from the source:
--   - encoding: a quadripartite state on ABCD → a density matrix on (A × B) × (C × D), marginals ρ_AC, ρ_BD by explicit partial traces and H(C), H(D) as partial traces of those marginals; reason: regrouping the tensor factors is a relabelling of the product basis and changes no entropy
-- source:
--   arXiv:quant-ph/0506050v1, Lemma 8 (Joint subadditivity of conditional entropy), p. 81

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_53.hex_4a.Def_QAlgorithms_Papers_Independent_Information100_P67
import Definitions.hex_31.hex_d9.Def_YardMAC_Supplementary_Entropy

noncomputable section

namespace YardMAC.Supplementary

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P67 (conditionalEntropy)

/-- Lemma 8 (Joint subadditivity of conditional entropy), (6.16), p. 81 (PDF 90).
For any state `ρ` on `ABCD` (written on `(A × B) × (C × D)`, any finite systems):
`H(AB|CD) ≤ H(A|C) + H(B|D)`, with `H(X|Y) = H(XY) − H(Y)` in bits and the marginals
`ρ_{AC} = Tr_{BD} ρ`, `ρ_{BD} = Tr_{AC} ρ`. -/
theorem lemma_8 {A B C D : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (ρ : Matrix ((A × B) × (C × D)) ((A × B) × (C × D)) ℂ) (hρ : IsDensityMatrix ρ) :
    conditionalEntropy ρ ≤
      conditionalEntropy (acMarginal ρ) + conditionalEntropy (bdMarginal ρ) := by sorry

end YardMAC.Supplementary
