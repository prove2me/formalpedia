-- Prove2me | Theorems.hex_f5.hex_c1.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_ThetaFrame_act_rat_free
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.ThetaFrame.act_rat_free
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:55:22.967952+00:00
-- url     : https://prove2.me/theorems/f5c18276-9a40-556d-a8a2-552c38907236
-- title:
--   Theta Frame: act rat free
-- statement:
--   The Theta Frame construction uses the act rat free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaMeasureLocallyFiniteInvariant.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaMeasureLocallyFiniteInvariant.lean#L59-L66

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_2f.hex_e7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleCompactSetsStatement
import Definitions.hex_a2.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaMeasureNonzeroVectorsBoundStatement
import Definitions.hex_a0.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjectionsStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_09.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_FreeOpen
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Definitions.hex_93.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureLocallyFiniteInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.ThetaFrame
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable [NumberField F]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.ThetaFrame.act_rat_free {σ : E →ₐ[F] E} {M n : ℕ} {J : Matrix (Fin M) (Fin M) E} (γ : HFinIn (AF F) σ J)
    {X : Fin n → Fin M → E} (hX : LinearIndependent E X) :
    ∃ X' : Fin n → Fin M → E, LinearIndependent E X' ∧
      actW (AF F) σ J γ.1 (ratTup (AF F) X) = ratTup (AF F) X' := by sorry
