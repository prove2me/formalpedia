-- Prove2me | Theorems.hex_f5.hex_86.Thm_GlobalTheory_CompHS_FinFr_fac_nrm_indep
-- name    : GlobalTheory.CompHS.FinFr.fac_nrm_indep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:32:54.377418+00:00
-- url     : https://prove2.me/theorems/f586afc5-eb01-56bf-a707-f7b88a3902fa
-- title:
--   Fin Fr: fac nrm indep
-- statement:
--   The Fin Fr construction uses the fac nrm indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonExtension.lean#L115-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonExtension.lean#L115-L117

import Mathlib
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_61.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsCdvrFiniteExtension
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralFramedPointBaseChangeStable
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_8e.hex_c9.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_VVAlgebraMapNonneg
import Definitions.hex_50.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open NumberField IsDedekindDomain TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.AllWt GlobalTheory.FlagTan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {K : Type} [Field K] [NumberField K] [Algebra c.F K] {y : FrPt Xo c K}
  {v : FinitePlace K}

theorem GlobalTheory.CompHS.FinFr.fac_nrm_indep (F F' : FinFr y v) (e : Ix Dw → ℤ) :
    F.fac e = F'.fac e ∧ ∀ f ∈ secZ Xo c e, F.nrm f = F'.nrm f := by sorry
