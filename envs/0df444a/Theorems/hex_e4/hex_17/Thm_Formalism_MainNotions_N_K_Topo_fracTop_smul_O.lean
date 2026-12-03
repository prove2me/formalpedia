-- Prove2me | Theorems.hex_e4.hex_17.Thm_Formalism_MainNotions_N_K_Topo_fracTop_smul_O
-- name    : Formalism.MainNotions.N.K.Topo.fracTop_smul_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:27.123382+00:00
-- url     : https://prove2.me/theorems/e417a683-c868-5810-b15e-eb7bc633e1ca
-- title:
--   Topo: frac Top smul O
-- statement:
--   The Topo construction uses the frac Top smul O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L368-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/ExistsWildInertiaCyclotomicGenerator.lean#L368-L369

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
variable {D : D7} (i : D.nd.Loc)

theorem Formalism.MainNotions.N.K.Topo.fracTop_smul_O : letI := fracTopology (D.nd.O i); ContinuousSMul (D.nd.O i) (FractionRing (D.nd.O i)) := by sorry
