-- Prove2me | Theorems.hex_e6.hex_93.Thm_GlobalTheory_CompanionTheory_InertOpen_continuous_finiteSingle
-- name    : GlobalTheory.CompanionTheory.InertOpen.continuous_finiteSingle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:57:14.050438+00:00
-- url     : https://prove2.me/theorems/e69342cb-624b-593f-8bb8-5800e61b1de7
-- title:
--   Inert Open: continuous finite Single
-- statement:
--   The Inert Open construction uses the continuous finite Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisOpenSubgroupLocalUnits.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisOpenSubgroupLocalUnits.lean#L15-L30

import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_20.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisOpenSubgroupLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertOpen
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.CompanionTheory.InertOpen.continuous_finiteSingle (v : HeightOneSpectrum (𝓞 L)) : Continuous (Neutral.B1.finiteSingle L v) := by sorry
