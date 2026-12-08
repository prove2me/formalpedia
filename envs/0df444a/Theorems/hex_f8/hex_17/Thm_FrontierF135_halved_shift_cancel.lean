-- Prove2me | Theorems.hex_f8.hex_17.Thm_FrontierF135_halved_shift_cancel
-- name    : FrontierF135.halved_shift_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:26:25.644642+00:00
-- url     : https://prove2.me/theorems/f817a126-c53c-5801-818c-7d10081dddac
-- title:
--   Halved shift cancel: 7. Halved distance arrow-core shifted block coefficient: (wu + wv)/2 - wu/2 - wv/2 = 0!
-- statement:
--   7. Halved distance arrow-core shifted block coefficient: (wu + wv)/2 - wu/2 - wv/2 = 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF135.halved_shift_cancel` from `src/lean/HalvedFoldedCubesSNFCore.lean` (`ARR-2026-5RDX85B6MX8MXRD6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Halved Hypercubes 1/2 Q_d and Folded Hypercubes FQ_d: Exponential Nullity Collapse vs. Closed-Form Walsh-Hadamard Nonsingularity", AIRR.SCIENCE record ARR-2026-5RDX85B6MX8MXRD6, https://airr.science/papers/ARR-2026-5RDX85B6MX8MXRD6/ â€” src/lean/HalvedFoldedCubesSNFCore.lean#L65-L66

theorem FrontierF135.halved_shift_cancel (au av dotuv : Int) :
    (au + av - dotuv) - au - av = -dotuv := by sorry
