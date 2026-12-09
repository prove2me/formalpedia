-- Prove2me | Theorems.hex_f2.hex_51.Thm_TwinModuleCore_multipartite3_rank
-- name    : TwinModuleCore.multipartite3_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:17:29.055924+00:00
-- url     : https://prove2.me/theorems/f25190ab-67ad-50b2-a1e4-37cc58324da5
-- title:
--   Multipartite3 rank: 22. Complete multipartite 3-part spanning tree exponent sum: (a-1)+(b-1)+(c-1)+2 = a+b+c-1
-- statement:
--   22. Complete multipartite 3-part spanning tree exponent sum: (a-1)+(b-1)+(c-1)+2 = a+b+c-1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.multipartite3_rank` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L144-L147

theorem TwinModuleCore.multipartite3_rank (a b c : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    (a - 1) + (b - 1) + (c - 1) + 2 = a + b + c - 1 := by sorry
