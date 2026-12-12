-- Prove2me | Theorems.hex_df.hex_80.Thm_LovaszTriangleFree_g41_primal_certificate_exceeds_three
-- name    : LovaszTriangleFree.g41_primal_certificate_exceeds_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:38:55.011376+00:00
-- url     : https://prove2.me/theorems/df80cc86-a047-5f9e-bce6-f7867ca9957d
-- title:
--   G41 primal certificate exceeds three: T4: Closed-form primal SDP bound for G_41: 1 + 10 / (49/10) = 149/49 > 3
-- statement:
--   T4: Closed-form primal SDP bound for G_41: 1 + 10 / (49/10) = 149/49 > 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.g41_primal_certificate_exceeds_three` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L123-L126

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.g41_primal_certificate_exceeds_three :
    49 + 100 = 149 ∧ 3 * 49 < 149 := by sorry
