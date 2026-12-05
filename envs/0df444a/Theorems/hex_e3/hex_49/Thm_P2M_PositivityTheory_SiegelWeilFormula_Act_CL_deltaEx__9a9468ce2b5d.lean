-- Prove2me | Theorems.hex_e3.hex_49.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_CL_deltaEx__9a9468ce2b5d
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_CL_deltaEx__9a9468ce2b5d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:33:36.558682+00:00
-- url     : https://prove2.me/theorems/e3496c35-f4a7-5616-b5cd-9d8369c63ba8
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act CL delta Ex  9a9468ce2b5d: P2 M Positivity Theory Siegel Weil Formula Act CL delta Ex  9a9468ce2b5d
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act CL delta Ex  9a9468ce2b5d construction uses the P2 M Positivity Theory Siegel Weil Formula Act CL delta Ex  9a9468ce2b5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ExistsSigmaNe.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ExistsSigmaNe.lean#L29-L35

import Definitions.hex_8c.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOfParts
import Definitions.hex_bf.hex_4c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ExistsSigmaNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_CL_deltaEx__9a9468ce2b5d (h : IsCMExt F E σ) (ε : ℤˣ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -(((ε : ℤ) : E) * δ) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«CL».«deltaEx'» := P2M_PositivityTheory_SiegelWeilFormula_Act_CL_deltaEx__9a9468ce2b5d
