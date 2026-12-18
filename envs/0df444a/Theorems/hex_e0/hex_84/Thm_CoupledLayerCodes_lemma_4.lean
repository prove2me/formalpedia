-- Prove2me | Theorems.hex_e0.hex_84.Thm_CoupledLayerCodes_lemma_4
-- name    : CoupledLayerCodes.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:51.337484+00:00
-- url     : https://prove2.me/theorems/e0843d39-4129-5596-9191-b392788cd13f
-- title:
--   Lemma 4 — overlap of $A(e,\tilde f)$ and $A(e',\tilde f)$ for general excitations
-- statement:
--   **Lemma 4.** In the setting of Lemma 3, let the excitations $\mathcal E^{(\tilde f)}$ be non-identity operators with mutually disjoint supports that are permuted freely by $G$. The supports of $A(e,\tilde f)$ and $A(e',\tilde f)$ overlap in the layers $\tilde q_2$ if and only if there exists a unique $g\in G$ such that $\mathrm{Supp}(e')=\mathrm{Supp}(e)\cdot g$ and $\mathrm{Supp}(\tilde f)\cap\mathrm{Supp}(\mathcal U_g(\tilde f))\ne\emptyset$.
--
--   Differences from the source:
--   - reading: excitations "of Pauli type τ(f̃)" with "supports … mutually disjoint and freely permuted by G" → IsExcFamily: every e is a non-identity operator, distinct members have disjoint supports, the image of a support under g is again a support, and Supp(e) · g = Supp(e) only for g = 1; reason: an excitation creates excitations, so it is not the identity; without this, e = e′ = 1 with G trivial and f̃ ≠ 1 has no overlap while g = 1 satisfies the right-hand side
--   - reading: "the supports … overlap in layers q̃₂" → the layer parts of A(e, f̃) and A(e′, f̃) have intersecting supports; reason: as in Lemma 3
--   - generalization: excitations "of Pauli type τ(f̃)"; f̃ a stabilizer representative of ℱ → excitations of any Pauli content (no type condition); f̃ any Pauli operator on Q₂; reason: the lemma uses only the supports of e, e′ and f̃; the paper's case is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 4, p. 38

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

namespace CoupledLayerCodes

/-- **Lemma 4** (arXiv:2608.10069v1, Appendix C, p. 38). For a family of excitations
`ℰ^{(f̃)}` with mutually disjoint supports freely permuted by `G`: the supports of `A(e, f̃)` and
`A(e', f̃)` overlap in the layers `q̃₂` if and only if there exists a unique `g ∈ G` such that
`Supp(e') = Supp(e) · g` and `Supp(f̃) ∩ Supp(𝒰_g(f̃)) ≠ ∅`. -/
theorem lemma_4 {G Q1 Q2 I : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (E : I → Pauli Q1) (hE : IsExcFamily act1 E) (F : Pauli Q2) (i i' : I) :
    ((layerA act1 c rep2 elt2 (E i) F).support ∩
        (layerA act1 c rep2 elt2 (E i') F).support).Nonempty ↔
      ∃! g : G, (E i').support = (E i).support.image (fun q => act1 q g) ∧
        (F.support ∩ (actL act2 c g F).support).Nonempty := by sorry

end CoupledLayerCodes
