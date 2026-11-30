-- Prove2me | Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
-- name    : V7.Stage1E03.legacyInstance_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:32:37.166416+00:00
-- url     : https://prove2.me/theorems/f02cf222-178d-5dee-b9d4-3b56a6db7601
-- title:
--   Stage1 E03: legacy Instance L
-- statement:
--   The Stage1 E03 construction uses the legacy Instance L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L72-L75
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L72-L75

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.legacyInstance_L (inst : PositiveInstance 2 d x0)
    (eps : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) :
    (legacyInstance inst eps heps hG).L = inst.L := by sorry

attribute [defeq] V7.Stage1E03.legacyInstance_L
