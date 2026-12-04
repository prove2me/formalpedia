-- Prove2me | Theorems.hex_ed.hex_a9.Thm_PositivityTheory_SiegelWeilFormula_Act_CL_exists_sigma_ne
-- name    : PositivityTheory.SiegelWeilFormula.Act.CL.exists_sigma_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:43.094837+00:00
-- url     : https://prove2.me/theorems/eda91365-de80-55f3-b222-5015123b79b0
-- title:
--   CL: exists sigma ne
-- statement:
--   The CL construction uses the exists sigma ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ExistsSigmaNe.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ExistsSigmaNe.lean#L17-L27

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

theorem PositivityTheory.SiegelWeilFormula.Act.CL.exists_sigma_ne (h : IsCMExt F E σ) : ∃ x : E, σ x ≠ x := by sorry
