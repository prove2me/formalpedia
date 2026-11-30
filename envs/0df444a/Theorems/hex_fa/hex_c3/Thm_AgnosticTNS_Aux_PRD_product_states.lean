-- Prove2me | Theorems.hex_fa.hex_c3.Thm_AgnosticTNS_Aux_PRD_product_states
-- name    : AgnosticTNS.Aux.PRD.product_states
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:59:41.585147+00:00
-- url     : https://prove2.me/theorems/fac32172-661c-5471-b314-288a1128a669
-- title:
--   Dimension-one bonds and edgeless graphs give exactly the product states (Definition 2.1)
-- statement:
--   This formalizes the sentence after Definition 2.1 of Caro–McHugh–Strelchuk ("For an edgeless graph the union contains the unique empty weight function, and the class consists of pure product states") and the special case of "an edge of dimension one can be removed" in which every edge has dimension one.
--
--   Let $G=([n],E)$ be a graph and let $S_d(G,w)$, $S_d(G,\chi)$ be the tensor network state classes of Definition 2.1.
--
--   1. If $w(e)=1$ for every edge $e$, then $S_d(G,w)$ is exactly the set of normalised product vectors:
--   $$
--   S_d(G,w)=\Bigl\{\psi:\ \psi_{i_1,\dots,i_n}=\prod_{v\in[n]}f_v(i_v)\ \text{for some } f_v:[d]\to\mathbb C,\ \ \sum_{i}|\psi_i|^2=1\Bigr\}.
--   $$
--   2. For the edgeless graph $\overline{K}_n$ and every $\chi$, the class $S_d(\overline{K}_n,\chi)$ equals the same set of normalised product vectors.
--
--   **Formalization Note** The classes are the platform definitions `AgnosticTNS.TNS` and `AgnosticTNS.TNSchi`; the edgeless graph is `⊥ : SimpleGraph (Fin n)`. Global phases are not identified.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Definition 2.1 and the two paragraphs after it ('For an edgeless graph ... the class consists of pure product states'; 'an edge of dimension one can be removed without changing S_d(G, w)'), p.12

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
open AgnosticTNS

namespace AgnosticTNS.Aux.PRD

theorem product_states {n : ℕ} (d χ : ℕ) :
    (∀ (G : SimpleGraph (Fin n)) (w : G.edgeSet → ℕ), (∀ e, w e = 1) →
      TNS d G w = {ψ | (∃ f : Fin n → Fin d → ℂ, ψ = fun i => ∏ v, f v (i v)) ∧
        ∑ x, ‖ψ x‖ ^ 2 = 1}) ∧
    TNSchi d (⊥ : SimpleGraph (Fin n)) χ =
      {ψ | (∃ f : Fin n → Fin d → ℂ, ψ = fun i => ∏ v, f v (i v)) ∧ ∑ x, ‖ψ x‖ ^ 2 = 1} := by sorry

end AgnosticTNS.Aux.PRD
