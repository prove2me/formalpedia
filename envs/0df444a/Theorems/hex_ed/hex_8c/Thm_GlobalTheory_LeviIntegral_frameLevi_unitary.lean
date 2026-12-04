-- Prove2me | Theorems.hex_ed.hex_8c.Thm_GlobalTheory_LeviIntegral_frameLevi_unitary
-- name    : GlobalTheory.LeviIntegral.frameLevi_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:18:04.888853+00:00
-- url     : https://prove2.me/theorems/ed8c2f04-a330-5310-a6b4-cb4dac23a681
-- title:
--   Levi Integral: frame Levi unitary
-- statement:
--   The Levi Integral construction uses the frame Levi unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L73-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralLeviElementExists.lean#L73-L94

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_b8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviElementExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory GlobalTheory.LeviIntegral
open scoped Matrix TensorProduct
open Formalism.UG (cT hform)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (sigR inclR JR hR HR HA)
variable {A : Type} [CommRing A] (s : A →+* A) {n r : ℕ}
variable {s} {J : Matrix (Fin n) (Fin n) A} {E0 F0 : Matrix (Fin n) (Fin r) A}

theorem GlobalTheory.LeviIntegral.frameLevi_unitary (hs : ∀ x, s (s x) = x) (hJ : cT s J = J) (hEE : cT s E0 * J * E0 = 0)
    (hFF : cT s F0 * J * F0 = 0) (hFE : cT s F0 * J * E0 = 1) (hEF : cT s E0 * J * F0 = 1)
    {a b : Matrix (Fin r) (Fin r) A} (ha : a + cT s b + cT s b * a = 0) (hb : b + cT s a + cT s a * b = 0) :
    cT s (frameLevi s J E0 F0 a b) * J * frameLevi s J E0 F0 a b = J := by sorry
