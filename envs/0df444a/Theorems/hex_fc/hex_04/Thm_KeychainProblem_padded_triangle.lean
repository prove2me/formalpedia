-- Prove2me | Theorems.hex_fc.hex_04.Thm_KeychainProblem_padded_triangle
-- name    : KeychainProblem.padded_triangle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:15:12.038022+00:00
-- url     : https://prove2.me/theorems/fc047ef1-d160-5282-bd0a-3dc798bb1ee0
-- title:
--   The padded complement-transpose encodes downward-facing permutations
-- statement:
--   Let $M$ be the Boolean adjacency matrix of a balanced bipartite graph with $n$ vertices per side. Let $A$ be the $(n+1)$-by-$(n+1)$ matrix obtained from the transpose of the entrywise complement of $M$ by inserting an all-ones first row and an all-ones last column. Then
--   $$
--   M\text{ admits downward-facing vertex orders}\quad\Longleftrightarrow\quad A\text{ admits row and column orders with a full upper triangle}.
--   $$
--   The first condition requires every edge to go from a left vertex to a right vertex of equal or greater rank. The second includes the diagonal. This equivalence supplies the matrix step of the reduction to keychain order selection.
-- source:
--   Deo-Campo Vuong et al., The Keychain Problem, https://arxiv.org/abs/2509.06187v2, Appendix F.1.3, Theorem 3 proof, pp. 43–44, including Eq. (6).

import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection
open KeychainProblem

theorem KeychainProblem.padded_triangle (n : ℕ) (M : Fin n → Fin n → Bool)
    (A : Fin (n+1) → Fin (n+1) → Bool)
    (hrow : ∀ j, A 0 j = true) (hcol : ∀ i, A i (Fin.last n) = true)
    (hbody : ∀ l r : Fin n, A r.succ l.castSucc = !M l r) :
    DFBPYes M ↔ PermEquivFullUpper A := by sorry
