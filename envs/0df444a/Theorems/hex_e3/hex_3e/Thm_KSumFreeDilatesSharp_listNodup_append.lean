-- Prove2me | Theorems.hex_e3.hex_3e.Thm_KSumFreeDilatesSharp_listNodup_append
-- name    : KSumFreeDilatesSharp.listNodup_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:18:08.53223+00:00
-- url     : https://prove2.me/theorems/e33eb82d-082e-5108-976a-67269fd8efa1
-- title:
--   List Nodup append (ARR-2026-57BP7YTQM8956TRP)
-- statement:
--   Formalized theorem `KSumFreeDilatesSharp.listNodup_append` from **Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Continuous 3-Sum-Free Sets, and Machine-Certified Audit of Hegarty-Ognissanti** (`ARR-2026-57BP7YTQM8956TRP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L307-L315

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.listNodup_append : ∀ (l1 l2 : List Nat),
    listNodup l1 → listNodup l2 → (∀ x, x ∈ l1 → ¬ (x ∈ l2)) → listNodup (l1 ++ l2) := by sorry
