-- Prove2me | Theorems.hex_e8.hex_8c.Thm_IdentifyControl_KR_Cover_cover_yes
-- name    : IdentifyControl.KR.Cover.cover_yes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:49:16.243479+00:00
-- url     : https://prove2.me/theorems/e88c72d4-f2f8-58f1-a5eb-481487d0b1d2
-- title:
--   Completeness of the Khot–Regev cover: $\mathrm{val}(G)\ge1-\eta$ gives $|X'|\ge(1-2L\eta)|V(H)|$
-- statement:
--   Completeness of the Khot–Regev cover construction (the YES direction of Theorem 3.2 of Khot and Regev, through Lemmas 3.3, 3.4, 3.6 and 3.8).
--
--   Let $G$ be a Unique Games instance with alphabet $[N]$, $N\ge1$, and $m\ge1$ constraints, and let $H=H(G,\ell,L)$ be the cover construction with $\ell,L\ge1$. If
--
--   $$
--   \mathrm{val}(G)\ge1-\eta,
--   $$
--
--   then there are a labeling $\lambda$ of $H$ and a set $X'$ of variables of $H$ with
--
--   $$
--   |X'|\ge(1-2L\eta)\,|V(H)|
--   $$
--
--   such that $\lambda$ satisfies every constraint of $H$ between two variables of $X'$.
--
--   A labeling of $G$ that violates at most $\eta m$ constraints makes at most $2\eta m$ half-edges bad; a variable $x=(h,s)$ of $H$ is put into $X'$ when none of its $L$ slots points to a bad half-edge, and $\lambda(x)$ is the label of the source of $h$. This is the completeness half of the passage from the Unique Games Conjecture to the Strong Unique Games Conjecture.
--
--   **Formalization Note** The bound $1-2L\eta$ is the product of the losses of Lemmas 3.3–3.8 in this composite form (Khot and Regev track $1-\eta$ at each step with rescaled parameters).
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, proof of Theorem 3.2 (pp. 6-8): completeness parts of Lemmas 3.3, 3.4, 3.6, 3.8

import Mathlib
import Definitions.hex_14.hex_86.Def_IdentifyControl_KRCover

set_option autoImplicit false

namespace IdentifyControl.KR.Cover

theorem cover_yes (G : UGInst) (ℓ L : ℕ) (hℓ : 1 ≤ ℓ) (hL : 1 ≤ L) (hN : 0 < G.N)
    (hM : 0 < G.edges.length) (η : ℝ) (hv : 1 - η ≤ G.val) :
    ∃ (lab : Fin (H G ℓ L).n → Fin (H G ℓ L).N) (X' : Finset (Fin (H G ℓ L).n)),
      (1 - 2 * L * η) * (H G ℓ L).n ≤ X'.card ∧
      ∀ e ∈ (H G ℓ L).edges, e.1 ∈ X' → e.2.1 ∈ X' → e.2.2 (lab e.1) = lab e.2.1 := by sorry

end IdentifyControl.KR.Cover
