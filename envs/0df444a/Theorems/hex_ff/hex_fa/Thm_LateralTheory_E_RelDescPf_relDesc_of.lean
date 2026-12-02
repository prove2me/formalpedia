-- Prove2me | Theorems.hex_ff.hex_fa.Thm_LateralTheory_E_RelDescPf_relDesc_of
-- name    : LateralTheory.E.RelDescPf.relDesc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T16:15:16.906499+00:00
-- url     : https://prove2.me/theorems/fffa76b5-44c1-57d6-a3b7-d01ae2ca8d7c
-- title:
--   Rel Desc Pf: rel Desc of
-- statement:
--   The Rel Desc Pf construction uses the rel Desc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelDescPf.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelDescPf.lean#L51-L65

import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.RelDescPf

theorem LateralTheory.E.RelDescPf.relDesc_of (hEq : RelEqvInj) (hC : CechEqv) (hL : LevelInj) : LateralTheory.E.TruncationKernel.RelDesc := by sorry
