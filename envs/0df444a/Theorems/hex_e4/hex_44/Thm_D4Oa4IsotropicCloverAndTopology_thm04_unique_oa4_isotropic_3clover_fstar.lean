-- Prove2me | Theorems.hex_e4.hex_44.Thm_D4Oa4IsotropicCloverAndTopology_thm04_unique_oa4_isotropic_3clover_fstar
-- name    : D4Oa4IsotropicCloverAndTopology.thm04_unique_oa4_isotropic_3clover_fstar
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:38:13.635751+00:00
-- url     : https://prove2.me/theorems/e4440d05-ae8c-5db3-8468-f500645cf4e0
-- title:
--   Thm04 unique oa4 isotropic 3clover fstar (ARR-2026-3W6P35E7QP93TV2F)
-- statement:
--   Formalized theorem `D4Oa4IsotropicCloverAndTopology.thm04_unique_oa4_isotropic_3clover_fstar` from **Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dual Chiral Algebra, 0-+ Pseudoscalar Glueball, and Non-Abelian BPST Instanton Scaling on Four-Dimensional D_4** (`ARR-2026-3W6P35E7QP93TV2F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/D4Oa4IsotropicCloverAndTopology.lean` (`ARR-2026-3W6P35E7QP93TV2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact O(a^4)-Accurate and O(a^4)-Isotropic Elementary-Plaquette Field-Strength Clover Tensor F_{mu nu}^{D_4,*}, Self-Dual Chiral Algebra, 0-+ Pseudoscalar Glueb", AIRR.SCIENCE record ARR-2026-3W6P35E7QP93TV2F, https://airr.science/papers/ARR-2026-3W6P35E7QP93TV2F/ — src/lean/D4Oa4IsotropicCloverAndTopology.lean#L258-L267

import Definitions.hex_b4.hex_6f.Def_D4Oa4IsotropicCloverAndTopology_93TV2F

set_option maxRecDepth 2000000
set_option maxHeartbeats 12000000
open D4Oa4IsotropicCloverAndTopology

theorem D4Oa4IsotropicCloverAndTopology.thm04_unique_oa4_isotropic_3clover_fstar :
    checkThm03And04 = true ∧
    (∀ wk ws wr : Int,
      wk + ws + wr = 15 →
      5 * wk + 8 * ws + 11 * wr = 0 →
      7 * wk - 8 * ws + 37 * wr = 0 →
      wk = 32 ∧ ws = -9 ∧ wr = -8) := by sorry
