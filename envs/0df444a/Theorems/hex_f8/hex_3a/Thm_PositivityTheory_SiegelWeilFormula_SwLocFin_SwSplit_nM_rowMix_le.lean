-- Prove2me | Theorems.hex_f8.hex_3a.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_SwSplit_nM_rowMix_le
-- name    : PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.nM_rowMix_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:01:52.357297+00:00
-- url     : https://prove2.me/theorems/f83adbf7-58fb-51b1-8f2f-320cdfbe5079
-- title:
--   Sw Split: n M row Mix le
-- statement:
--   The Sw Split construction uses the n M row Mix le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/TracePairSums/ShellConj.lean#L96-L107

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_ec.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_TracePairSums_ShellConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit
open PositivityTheory.SiegelWeilFormula.SwLocFin HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter
  Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.SwLocFin.SwSplit.nM_rowMix_le (v : HeightOneSpectrum (𝓞 F)) {n M : ℕ} (C1 : ℝ)
    (hmul : ∀ (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (y : Matrix (Fin n) (Fin M) (Fv F v ⊗[F] E)),
      nM v (x * y) ≤ C1 * nM v x * nM v y)
    (x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) (Y : Fin n → Fin M → Fv F v ⊗[F] E) :
    nM v (rowMix x Y) ≤ C1 * nM v x * nM v Y := by sorry
