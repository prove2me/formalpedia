-- Prove2me | Theorems.hex_fc.hex_10.Thm_LateralTheory_E_ChartsPf_D_affine
-- name    : LateralTheory.E.ChartsPf.D_affine
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:14.407664+00:00
-- url     : https://prove2.me/theorems/fc107a98-e7b3-59e2-a521-7c1ae4436c06
-- title:
--   Charts Pf: D affine
-- statement:
--   The Charts Pf construction uses the D affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChartsPf.lean#L16-L17

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_96.hex_98.Def_Development_EtaleCohomology_EtaleSheaves_ChartsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.ChartsPf
attribute [local instance] MvPolynomial.gradedAlgebra

theorem LateralTheory.E.ChartsPf.D_affine (i : Fin 2) : IsAffineOpen (D i) := by sorry
