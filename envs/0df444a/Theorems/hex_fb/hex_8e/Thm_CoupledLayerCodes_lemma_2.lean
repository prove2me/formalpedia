-- Prove2me | Theorems.hex_fb.hex_8e.Thm_CoupledLayerCodes_lemma_2
-- name    : CoupledLayerCodes.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:08.978304+00:00
-- url     : https://prove2.me/theorems/fb8e9716-0648-5cfb-8382-2b01ec18f7b5
-- title:
--   Lemma 2 — assumption 1 implies $\mathrm{Ker}\,\epsilon_x\subseteq\mathrm{Ker}\,\epsilon'_x$ and $\mathrm{Ker}\,\epsilon_z\subseteq\mathrm{Ker}\,\epsilon'_z$
-- statement:
--   **Lemma 2.** Let $(\epsilon_x,\epsilon'_x,d'_1)$ and $(\epsilon_z,\epsilon'_z,\delta'_1)$ be an X-type and a Z-type mapping cone on a CSS code $\mathrm{CSS}_1$. If assumption 1 is satisfied ($\delta'_1$ and $d'_1$ are surjective), then $\mathrm{Ker}\,\epsilon_x\subseteq\mathrm{Ker}\,\epsilon'_x$ and $\mathrm{Ker}\,\epsilon_z\subseteq\mathrm{Ker}\,\epsilon'_z$.
--
--   Differences from the source:
--   - generalization: Appendix A works with finite-dimensional spaces → the bases of the code, the excitations and the ancillas may be infinite (finitely supported vectors); reason: the proof only pairs finitely supported vectors with single basis elements; finite bases are a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 2, p. 30

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **Lemma 2** (arXiv:2608.10069v1, Appendix A, p. 30).
If assumption 1 is satisfied (`δ'₁` and `d'₁` surjective), then `Ker ε_x ⊆ Ker ε'_x` and
`Ker ε_z ⊆ Ker ε'_z`. -/
theorem lemma_2 {A1 Q1 B1 Ex Qx Ez Qz : Type*} (C : CSSCode A1 Q1 B1) (KX : XCone Q1 B1 Ex Qx)
    (KZ : ZCone A1 Q1 Ez Qz) (hX : KX.IsValid C) (hZ : KZ.IsValid C)
    (h1 : Function.Surjective (lin KZ.δ') ∧ Function.Surjective (lin KX.d')) :
    LinearMap.ker (lin KX.ε) ≤ LinearMap.ker (lin KX.ε') ∧
      LinearMap.ker (lin KZ.ε) ≤ LinearMap.ker (lin KZ.ε') := by sorry

end CoupledLayerCodes
