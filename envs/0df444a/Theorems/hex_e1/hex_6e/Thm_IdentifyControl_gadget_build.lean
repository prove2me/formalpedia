-- Prove2me | Theorems.hex_e1.hex_6e.Thm_IdentifyControl_gadget_build
-- name    : IdentifyControl.gadget_build
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:17.941757+00:00
-- url     : https://prove2.me/theorems/e16e133e-b025-5287-8626-1c3e35713d0d
-- title:
--   Set covers give identifying sets of size $k + \ell m$ (proof of Theorem 6.2)
-- statement:
--   Let $U = \{0, \dots, n-1\}$ be a ground set and $\mathcal S = \{T_0, \dots, T_{r-1}\}$ a family of subsets of $U$ whose union is $U$. Put $k = \lceil \log_2 n \rceil$ and $\ell = 2^k$, and let $E = \{e_{T,i} : T \in \mathcal S,\ i \in [\ell]\} \cup \{e'_j : 0 \le j < k\}$ be the coordinate set of the set-cover gadget. Let $X \subseteq \{0,1\}^E$ be the gadget point set: the points $\bar x^h$ ($0 \le h < \ell$), which are $0$ on every $e_{T,i}$ and carry the binary code of $h$ on $e'_0, \dots, e'_{k-1}$, together with the points $x^{u,i}$ ($u \in U$, $i \in [\ell]$), which carry the binary code of $u$ on the $e'_j$ and the indicator of $u \in T$ on $e_{T,i}$, and are $0$ on $e_{T,i'}$ for $i' \neq i$. A set $S \subseteq E$ is *identifying* for $X$ when any two distinct points of $X$ differ on some coordinate of $S$.
--
--   If $\mathcal C \subseteq \mathcal S$ is a set cover of $U$, then there is an identifying set $S$ for $X$ with
--
--   $$
--   |S| = k + \ell \cdot |\mathcal C|.
--   $$
--
--   This is the upper-bound half of the gap argument in the proof of Theorem 6.2: a minimum identifying set for $X$ has size at most $k + \ell \cdot m^*$, where $m^*$ is the minimum set-cover size. The set is $\{e'_j : j < k\} \cup \{e_{T,i} : T \in \mathcal C,\ i \in [\ell]\}$.
--
--   **Formalization Note** The family is `fam : Fin r → Finset (Fin n)`, the coordinates are `Arc n r = (Fin r × Fin ℓ) ⊕ Fin k`, and the point set is `Xsc fam` from the definition `IdentifyControl_SetCoverX`. The hypothesis `hcov` says that the whole family covers $U$, as the source assumes of a Set Cover instance.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, proof of Theorem 6.2, p. 18 (PDF 19), sentence after Claim 6.3: 'there is an identifying set for X of size k + l m*'

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX

set_option autoImplicit false

namespace IdentifyControl
open SCX

theorem gadget_build {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (C : Finset (Fin r)) (hC : ∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) :
    ∃ S : Finset (Arc n r), IsIdentifying (Xsc fam) S ∧ S.card = kk n + ll n * C.card := by sorry

end IdentifyControl
