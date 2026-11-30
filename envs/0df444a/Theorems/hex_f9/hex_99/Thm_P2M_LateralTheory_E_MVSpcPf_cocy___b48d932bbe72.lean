-- Prove2me | Theorems.hex_f9.hex_99.Thm_P2M_LateralTheory_E_MVSpcPf_cocy___b48d932bbe72
-- name    : P2M_LateralTheory_E_MVSpcPf_cocy___b48d932bbe72
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:11.700147+00:00
-- url     : https://prove2.me/theorems/f9999780-dee9-53c5-9e9a-e8d5038b9744
-- title:
--   P2 M Lateral Theory E MVSpc Pf cocy   b48d932bbe72: P2 M Lateral Theory E MVSpc Pf cocy   b48d932bbe72
-- statement:
--   The P2 M Lateral Theory E MVSpc Pf cocy   b48d932bbe72 construction uses the P2 M Lateral Theory E MVSpc Pf cocy   b48d932bbe72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L43-L46

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}

theorem P2M_LateralTheory_E_MVSpcPf_cocy___b48d932bbe72 {K : Cx R} {m : ℤ} (z : Cocycle K I m) (m' : ℤ) : δ m m' z.1 = 0 := by sorry

alias «LateralTheory».«E».«MVSpcPf».«cocy_δ» := P2M_LateralTheory_E_MVSpcPf_cocy___b48d932bbe72
