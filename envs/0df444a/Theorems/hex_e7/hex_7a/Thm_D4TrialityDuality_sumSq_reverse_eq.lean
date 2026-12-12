-- Prove2me | Theorems.hex_e7.hex_7a.Thm_D4TrialityDuality_sumSq_reverse_eq
-- name    : D4TrialityDuality.sumSq_reverse_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:11:45.714079+00:00
-- url     : https://prove2.me/theorems/e77a4c80-4257-53c2-afad-22ba47fafea5
-- title:
--   Sum Sq reverse eq (ARR-2026-4QXBFER5338X7V5N)
-- statement:
--   Formalized theorem `D4TrialityDuality.sumSq_reverse_eq` from **The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills** (`ARR-2026-4QXBFER5338X7V5N`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4TrialityDualityAndSymanzikDichotomy.lean` (`ARR-2026-4QXBFER5338X7V5N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The S3-Triality Square-Triangle Duality, Positive-Weight F^4 Isotropy, and Optical-Mode Kinematics in 4D D4 Lattice Yang-Mills", AIRR.SCIENCE record ARR-2026-4QXBFER5338X7V5N, https://airr.science/papers/ARR-2026-4QXBFER5338X7V5N/ — src/lean/D4TrialityDualityAndSymanzikDichotomy.lean#L414-L424

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem D4TrialityDuality.sumSq_reverse_eq : ∀ xs : List Nat, sumSq xs.reverse = sumSq xs := by sorry
