-- Prove2me | Theorems.hex_e1.hex_82.Thm_DCPSim_lemma_3
-- name    : DCPSim.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:35.872347+00:00
-- url     : https://prove2.me/theorems/e1821a5f-beba-5726-a942-94071f132d88
-- title:
--   Lemma 3 — supports in $\mathrm{Fix}(G)$ lie in $\Sigma_\Delta(G)$
-- statement:
--   Let $G\le D_n$ and $\psi\in\mathrm{Fix}(G)$. Then $\operatorname{supp}\psi\subseteq\Sigma_\Delta(G)=\{v:\delta|v\rangle=|v\rangle\ \forall\delta\in\Delta(G)\}$.
--
--   Differences from the source:
--   - encoding: subgroups G ≤ D_n of the unitary group → subgroups of the unit group (Mat n)ˣ contained in DCPGroup n = closure of {ω₈I, X_i, S_i, CZ_ij}; reason: Lean convention; D_n consists of unitaries, scalars ω₈^k are elements (no quotient), as in Definition 8
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Lemma 3, p. 11

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Lemma 3, p. 11. Let `G ≤ D_n` and `ψ ∈ Fix(G)`. Then
`supp ψ ⊆ Σ_Δ(G)`. -/
theorem lemma_3 {n : ℕ} (G : Subgroup (Mat n)ˣ) (hG : G ≤ DCPGroup n) (ψ : Bits n → ℂ)
    (hψ : ψ ∈ FixG G) :
    supp ψ ⊆ SigmaDelta G := by sorry

end DCPSim
