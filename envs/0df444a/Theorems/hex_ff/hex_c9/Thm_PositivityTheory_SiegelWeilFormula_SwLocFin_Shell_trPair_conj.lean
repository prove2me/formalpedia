-- Prove2me | Theorems.hex_ff.hex_c9.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_trPair_conj
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.trPair_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:14:01.771651+00:00
-- url     : https://prove2.me/theorems/ffc9f1cf-ed28-57d4-84d6-724a84c24fad
-- title:
--   Shell: tr Pair conj
-- statement:
--   The Shell construction uses the tr Pair conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/SetIntegralCharEqZero.lean#L513-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/SetIntegralCharEqZero.lean#L513-L516

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_cc.hex_64.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_trPair_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.trPair_conj (hcm : IsCMExt F E σ) {n : ℕ} (T b : HermR (Fv F v) σ n) (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    trPair (Fv F v) T.1 (conjM σ (1 + x) b.1) = trPair (Fv F v) T.1 b.1 +
      Algebra.trace (Fv F v) (Fv F v ⊗[F] E) (Matrix.trace (T.1 * b.1 * x)) + trPair (Fv F v) T.1 (cs σ x * b.1 * x) := by sorry
