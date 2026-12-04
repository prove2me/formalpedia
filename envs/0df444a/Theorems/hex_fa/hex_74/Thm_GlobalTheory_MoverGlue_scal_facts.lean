-- Prove2me | Theorems.hex_fa.hex_74.Thm_GlobalTheory_MoverGlue_scal_facts
-- name    : GlobalTheory.MoverGlue.scal_facts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:56.864804+00:00
-- url     : https://prove2.me/theorems/fa744144-c92e-56fe-b8bc-7a9e7602dcce
-- title:
--   Mover Glue: scal facts
-- statement:
--   The Mover Glue construction uses the scal facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteUnitaryMoverStandardLattice.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFiniteUnitaryMoverStandardLattice.lean#L36-L44

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_49.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteUnitaryMoverStandardLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.MoverGlue
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.MoverGlue.scal_facts (σ : R →+* R) (ε : R) (hε : ε * ε = ε) (hεσ : ε * σ ε = 0) :
    σ ε * σ ε = σ ε ∧ σ ε * ε = 0 ∧ ε * (1 - ε - σ ε) = 0 ∧ σ ε * (1 - ε - σ ε) = 0 ∧
      (1 - ε - σ ε) * ε = 0 ∧ (1 - ε - σ ε) * σ ε = 0 ∧ (1 - ε - σ ε) * (1 - ε - σ ε) = 1 - ε - σ ε := by sorry
