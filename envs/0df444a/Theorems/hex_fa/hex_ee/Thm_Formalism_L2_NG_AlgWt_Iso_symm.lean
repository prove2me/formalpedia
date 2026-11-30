-- Prove2me | Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
-- name    : Formalism.L2.NG.AlgWt.Iso.symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:25.343837+00:00
-- url     : https://prove2.me/theorems/faee1914-af74-4d46-b3fa-a125e649e88e
-- title:
--   Iso: symm
-- statement:
--   The Iso construction uses the symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L67-L71

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
open Formalism.L2.NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

theorem Formalism.L2.NG.AlgWt.Iso.symm {a b : AlgWt L n} (h : a.Iso b) : b.Iso a := by sorry
