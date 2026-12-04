-- Prove2me | Theorems.hex_f9.hex_81.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhitX_of_parts
-- name    : PositivityTheory.SiegelWeilFormula.Gunr.unrWhitX_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:59:58.716769+00:00
-- url     : https://prove2.me/theorems/f98116fa-7a78-56a9-b10f-6250c073a280
-- title:
--   Gunr: unr Whit X of parts
-- statement:
--   The Gunr construction uses the unr Whit X of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/Assemble.lean#L12-L19

import Definitions.hex_8d.hex_63.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_TraceDual
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
variable {F : Type} [Field F] [NumberField F]
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct

theorem PositivityTheory.SiegelWeilFormula.Gunr.unrWhitX_of_parts (hC : LocC) (hA : AlmostGood) : UnrWhitX := by sorry
