-- Prove2me | Theorems.hex_f3.hex_9a.Thm_EFXMultigraph_corollary_E_6
-- name    : EFXMultigraph.corollary_E_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:02:39.139495+00:00
-- url     : https://prove2.me/theorems/f39acd00-fbdd-5c81-9c71-c45f7ee89777
-- title:
--   Corollary E.6 — main case D: complete EFX, or the four dual bundle inequalities
-- statement:
--   Corollary E.6 (arXiv:2606.18665v1, p. 49). Given an allocation in main case D, either we can construct a complete EFX allocation, or: for all $1<i\le d$, $a_{q_i,p}\succeq_{q_i}b_{p,q_i}\cup A_{q_i}(X)=b_{p,q_i}\cup\bigcup_{u\ne q_i,p}a_{q_i,u}$; for $q=q_{d+1}$, $a_{q,p}\succeq_qb_{p,q}\cup A_q(X)=b_{p,q}\cup\bigcup_{i\in[d]}a_{q,q_i}\cup\bigcup_{j\in[\ell]}b_{r_j,q}$; for all $1<j\le\ell$, $a_{r_j,q}\succeq_{r_j}b_{q,r_j}\cup A_{r_j}(\hat X)=b_{q,r_j}\cup\bigcup_{u\ne r_j,q}a_{r_j,u}$; for $p=r_{\ell+1}$, $a_{p,q}\succeq_pb_{q,p}\cup A_p(\hat X)=b_{q,p}\cup\bigcup_{j\in[\ell]}a_{p,r_j}\cup\bigcup_{i\in[d]}b_{q_i,p}$, where $\hat X$ is the allocation after Update D.
--
--   Differences from the source:
--   - reading: "we can construct a complete EFX allocation" (no running-time claim) → ∃ Y, IsCompleteEFX I.v Y; reason: the statement claims a constructive existence without a complexity bound; in Lean the conclusion is existence of the allocation
--   - reading: main cases of Definition 3.3 with "four agents i, j, k, ℓ" (A, C, G) and "three agents i, j, k" (F); "k does not have a_{k,j}" → InMainCaseX: simple height-one, none of the preceding conditions, and the case condition; the agents of conditions A, C, G and F are pairwise distinct; 'has' is Possesses (nonempty a_{k,j} held exactly); reason: Lemma 6.1, the 'Not Case A' paragraph (p. 17) and Definition 8.1 say 'four distinct agents'; update F1 (Def. G.2) gives k and j different bundles
--   - reading: notation of Appendix E (p. 46): root p resenting q_1, …, q_k sorted increasingly by v_p(a_{p,q_i}); other agents r_1, …, r_ℓ sorted increasingly by v_q(a_{q,r_j}); d = k − 1, q = q_k → CaseDSetup p d q l r with q : Fin (d+1) → agents (paper q_i = q (i−1), q = q (Fin.last d)) and r : Fin l → agents (paper r_j = r (j−1)); the statement holds for every such labelling (ties in the sorting); reason: the paper fixes one sorted labelling; any labelling with ties broken arbitrarily is covered
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
-- source:
--   arXiv:2606.18665v1, Corollary E.6, p. 49 (PDF 49)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Corollary E.6 (arXiv:2606.18665v1, p. 49). Given an allocation in main case D (notation of
Appendix E, `q = q_{d+1}`, `p = r_{ℓ+1}`, `X̂` the result of Update D), either we can construct a
complete EFX allocation, or:
* for all `1 < i ≤ d`: `a_{q_i,p} ⪰_{q_i} b_{p,q_i} ∪ A_{q_i}(X) = b_{p,q_i} ∪ ⋃_{u ≠ q_i,p} a_{q_i,u}`;
* `a_{q,p} ⪰_q b_{p,q} ∪ A_q(X) = b_{p,q} ∪ ⋃_{i∈[d]} a_{q,q_i} ∪ ⋃_{j∈[ℓ]} b_{r_j,q}`;
* for all `1 < j ≤ ℓ`: `a_{r_j,q} ⪰_{r_j} b_{q,r_j} ∪ A_{r_j}(X̂) = b_{q,r_j} ∪ ⋃_{u ≠ r_j,q} a_{r_j,u}`;
* `a_{p,q} ⪰_p b_{q,p} ∪ A_p(X̂) = b_{q,p} ∪ ⋃_{j∈[ℓ]} a_{p,r_j} ∪ ⋃_{i∈[d]} b_{q_i,p}`. -/
theorem corollary_E_6 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : InMainCaseD U X)
    (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ) (r : Fin l → Fin n)
    (hset : CaseDSetup U X p d q l r) :
    (∃ Y : Alloc n m, IsCompleteEFX I.v Y) ∨
    ((∀ i : Fin (d + 1), 1 ≤ i.val → i.val < d →
        I.v (q i) (U.b p (q i) ∪ Aset U X (q i)) ≤ I.v (q i) (U.a (q i) p) ∧
        U.b p (q i) ∪ Aset U X (q i) =
          U.b p (q i) ∪ (Finset.univ.filter fun u => u ≠ q i ∧ u ≠ p).biUnion (U.a (q i))) ∧
      (I.v (q (Fin.last d)) (U.b p (q (Fin.last d)) ∪ Aset U X (q (Fin.last d))) ≤
          I.v (q (Fin.last d)) (U.a (q (Fin.last d)) p) ∧
        U.b p (q (Fin.last d)) ∪ Aset U X (q (Fin.last d)) =
          U.b p (q (Fin.last d)) ∪
            (Finset.univ : Finset (Fin d)).biUnion (fun i => U.a (q (Fin.last d)) (q i.castSucc)) ∪
            (Finset.univ : Finset (Fin l)).biUnion (fun j => U.b (r j) (q (Fin.last d)))) ∧
      ∀ Xhat, UpdateDResult U X p (q (Fin.last d)) Xhat →
        (∀ j : Fin l, 1 ≤ j.val →
          I.v (r j) (U.b (q (Fin.last d)) (r j) ∪ Aset U Xhat (r j)) ≤
              I.v (r j) (U.a (r j) (q (Fin.last d))) ∧
            U.b (q (Fin.last d)) (r j) ∪ Aset U Xhat (r j) =
              U.b (q (Fin.last d)) (r j) ∪
                (Finset.univ.filter fun u => u ≠ r j ∧ u ≠ q (Fin.last d)).biUnion (U.a (r j))) ∧
        (I.v p (U.b (q (Fin.last d)) p ∪ Aset U Xhat p) ≤ I.v p (U.a p (q (Fin.last d))) ∧
          U.b (q (Fin.last d)) p ∪ Aset U Xhat p =
            U.b (q (Fin.last d)) p ∪ (Finset.univ : Finset (Fin l)).biUnion (fun j => U.a p (r j)) ∪
              (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) p))) := by sorry

end EFXMultigraph
