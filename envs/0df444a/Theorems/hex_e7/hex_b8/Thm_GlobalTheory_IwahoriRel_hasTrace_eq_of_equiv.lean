-- Prove2me | Theorems.hex_e7.hex_b8.Thm_GlobalTheory_IwahoriRel_hasTrace_eq_of_equiv
-- name    : GlobalTheory.IwahoriRel.hasTrace_eq_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:38.616266+00:00
-- url     : https://prove2.me/theorems/e7b8c821-cf5f-5636-a51f-44b074c4c0d6
-- title:
--   Iwahori Rel: has Trace eq of equiv
-- statement:
--   The Iwahori Rel construction uses the has Trace eq of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L52-L71

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleIrreducibleTorusCharacters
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IwahoriRel
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep
variable {G W : Type} [Group G] [MeasurableSpace G] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.IwahoriRel.hasTrace_eq_of_equiv {W' : Type} [AddCommGroup W'] [Module ℂ W'] {μ : Measure G} {π : Representation ℂ G W}
    {π' : Representation ℂ G W'} (e : π.Equiv π') {f : G → ℂ} {c c' : ℂ} (h : HasTrace μ π f c)
    (h' : HasTrace μ π' f c') : c = c' := by sorry
