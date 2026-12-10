-- Prove2me | Theorems.hex_f3.hex_e9.Thm_GlobalTheory_PreStabU_signs
-- name    : GlobalTheory.PreStabU.signs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:30.645233+00:00
-- url     : https://prove2.me/theorems/f3e99777-3074-599a-885c-36ad634cf030
-- title:
--   Pre Stab U: signs
-- statement:
--   The Pre Stab U construction uses the signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryGeometricSideSeparableTest.lean#L263-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/IsobaricBaseChange/IntegralCoefficientBaseChange/UnitaryBaseChangeCharacters/UnitaryBaseChangeLinks/UnitaryGeometricSideSeparableTest.lean#L263-L354

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_77.hex_bc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_OrbitalIntegralUnitIndicatorEventuallyOneClassIm
import Definitions.hex_f4.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryConjugacySignProductStatement
import Definitions.hex_3f.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_KappaSignMultiplicative
import Definitions.hex_ea.hex_7b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryMassFormulaStatement
import Definitions.hex_08.hex_5f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_KappaConstantMulOfCoprimeEllipticPolynomialsImpo
import Definitions.hex_0f.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_FiniteTwistedClassesCharpoly
import Definitions.hex_7f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariantStatement
import Definitions.hex_00.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_55.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_EllipticCharpolySelfReciprocal
import Definitions.hex_39.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_LocalPointsIntegralAlmostAllStatement
import Definitions.hex_e5.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_EllipticCharpolyLocalRealisationStatement
import Definitions.hex_ec.hex_21.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_IntegralConjugacyAlmostAllStatement
import Definitions.hex_02.hex_7a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_FiniteEllipticCharpolysSupportStatement
import Definitions.hex_39.hex_b9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_MonicDivisorSignSumStatement
import Definitions.hex_89.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_AdelicClassCountProductStatement
import Definitions.hex_0b.hex_69.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_UnitaryGeometricSideSeparableTest
import Theorems.hex_c9.hex_5d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SimplePoleTwistedLift_SimplePole_rep
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PreStabU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
set_option maxHeartbeats 800000

theorem GlobalTheory.PreStabU.signs (hU : Unr E) (hn : 1 ≤ n) {S : Set (Pl E)} (hS : IsSection S) {P : E[X]} (hP : P ∈ Ell E n)
    (hgs : ∀ᶠ w in (cofinite : Filter (Pl E)), ∀ c : LocCl n P w, Good w c → ∀ Q : E[X], Q ∣ P →
      kapSign n w (atPl w Q) c.1.rep.1 = 1)
    (x : ∀ w, LocCl n P w) (hx : ∀ᶠ w in (cofinite : Filter (Pl E)), Good w (x w)) :
    ∑ᶠ d : Fac P, ∏ᶠ w ∈ S, kapSign n w (atPl w d.1.1) (x w).1.rep.1 =
      if ∃ r, ∀ w ∈ S, locCl hU r w = x w then 2 ^ nfac P else 0 := by sorry
