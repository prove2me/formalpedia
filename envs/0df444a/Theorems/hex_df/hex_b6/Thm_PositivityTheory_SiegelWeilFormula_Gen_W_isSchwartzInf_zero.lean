-- Prove2me | Theorems.hex_df.hex_b6.Thm_PositivityTheory_SiegelWeilFormula_Gen_W_isSchwartzInf_zero
-- name    : PositivityTheory.SiegelWeilFormula.Gen.W.isSchwartzInf_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:24:53.252809+00:00
-- url     : https://prove2.me/theorems/dfb69f23-d388-5617-998d-d0d4ed16e465
-- title:
--   W: is Schwartz Inf zero
-- statement:
--   The W construction uses the is Schwartz Inf zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/ExistsFinsetOfCofinite.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/ExistsFinsetOfCofinite.lean#L19-L22

import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
import Definitions.hex_0f.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_ExistsFinsetOfCofinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix

theorem PositivityTheory.SiegelWeilFormula.Gen.W.isSchwartzInf_zero {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n M : ℕ} :
    IsSchwartzInf (0 : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) := by sorry
