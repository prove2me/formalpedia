-- Prove2me | Theorems.hex_f2.hex_44.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60
-- name    : P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:54:21.781064+00:00
-- url     : https://prove2.me/theorems/f244266b-10ef-54f4-8a6e-b8e1e35c1782
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A continuous gram R  75c0945a1f60: P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A continuous gram R  75c0945a1f60
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A continuous gram R  75c0945a1f60 construction uses the P2 M Positivity Theory Siegel Weil Formula Sw Loc Fin Dual A continuous gram R  75c0945a1f60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L344-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalCharacterIntegrals/AnnihilatorDuality.lean#L344-L350

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
variable {v}

theorem P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60 (σ : E →ₐ[F] E) {M n : ℕ} (J : Matrix (Fin M) (Fin M) E) :
    Continuous (fun X : Fin n → Fin M → Fv F v ⊗[F] E => gramR (Fv F v) σ J X) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«SwLocFin».«DualA».«continuous_gramR'» := P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_continuous_gramR__75c0945a1f60
