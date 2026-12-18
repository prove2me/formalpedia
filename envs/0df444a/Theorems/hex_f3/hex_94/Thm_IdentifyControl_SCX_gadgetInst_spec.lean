-- Prove2me | Theorems.hex_f3.hex_94.Thm_IdentifyControl_SCX_gadgetInst_spec
-- name    : IdentifyControl.SCX.gadgetInst_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:19.818203+00:00
-- url     : https://prove2.me/theorems/f3943073-da05-5833-845d-2d89813e285e
-- title:
--   The explicit instance of the Set Cover reduction lists $X$ (Theorem 6.2)
-- statement:
--   Let $I$ be a Set Cover instance with ground set $U = \{0, \dots, n-1\}$ and sets $T_0, \dots, T_{r-1}$ such that every point lies in some set. Let $k = \lceil \log_2 n\rceil$, $\ell = 2^k$, and let $X \subseteq \{0,1\}^E$ be the set of the proof of Theorem 6.2, built on the arcs $E = \{e_{T,i}\} \cup \{e'_j\}$. Let $J$ be the explicitly listed instance `gadgetInst I`, whose ground set is $\{0, \dots, r\ell + k - 1\}$. Then
--
--   1. $J$ lists exactly $|X| = \ell\,(n + 1)$ distinct vectors;
--   2. there is a bijection $\varphi : E \to \{0, \dots, r\ell + k - 1\}$ such that for every $S \subseteq E$,
--
--   $$
--   S \text{ is identifying for } X \iff \varphi(S) \text{ is identifying for the vectors listed by } J .
--   $$
--
--   So the explicit code of $J$ represents the paper's $X$ faithfully, and minimum identifying sets of the two correspond.
--
--   **Formalization Note** $X$ is `Xsc I.sets.get` from `IdentifyControl_SetCoverX`; $J$ is `gadgetInst I` from `IdentifyControl_SetCoverGadget`, and `ExplicitInst.card` counts distinct listed vectors.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19): the set X and its use as an instance of the identifying set problem

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_45.hex_41.Def_IdentifyControl_SetCoverGadget

set_option autoImplicit false

namespace IdentifyControl.SCX

open SetCoverThreshold.SetCover

theorem gadgetInst_spec (I : SCInstance) (hcov : I.Coverable) :
    (gadgetInst I).card = ll I.n * (I.n + 1) ∧
    ∃ e : Arc I.n I.sets.length ≃ Fin (gadgetInst I).m, ∀ S : Finset (Arc I.n I.sets.length),
      IsIdentifying (Xsc I.sets.get) S ↔ IsIdentifying (gadgetInst I).toSet (S.map e.toEmbedding) := by
  sorry

end IdentifyControl.SCX
