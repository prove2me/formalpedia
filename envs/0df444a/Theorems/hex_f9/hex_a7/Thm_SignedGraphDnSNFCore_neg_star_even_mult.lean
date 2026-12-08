-- Prove2me | Theorems.hex_f9.hex_a7.Thm_SignedGraphDnSNFCore_neg_star_even_mult
-- name    : SignedGraphDnSNFCore.neg_star_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:51:30.870878+00:00
-- url     : https://prove2.me/theorems/f9a7fd8f-de25-5f83-b67f-89e699495826
-- title:
--   Neg star even mult: Exact even-n multiplicity sum for L(K_n, S_r^-) (n >= 4): 1 + 1 + 1 + (n - 4) + 1 = n
-- statement:
--   Exact even-n multiplicity sum for L(K_n, S_r^-) (n >= 4): 1 + 1 + 1 + (n - 4) + 1 = n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedGraphDnSNFCore.neg_star_even_mult` from `src/lean/SignedGraphDnSNFCore.lean` (`ARR-2026-7YV0F013W59C39YP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians and Incidence Matrices: D_n-Lattice Edge-Down Rigidity, Canonical Double-Cover Extensions, Sign", AIRR.SCIENCE record ARR-2026-7YV0F013W59C39YP, https://airr.science/papers/ARR-2026-7YV0F013W59C39YP/ â€” src/lean/SignedGraphDnSNFCore.lean#L73-L76

theorem SignedGraphDnSNFCore.neg_star_even_mult (n : Nat) (hn : 4 <= n) :
    1 + 1 + 1 + (n - 4) + 1 = n := by sorry
