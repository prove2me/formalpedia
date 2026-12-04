-- Prove2me | Theorems.hex_e3.hex_9a.Thm_GlobalTheory_IwahoriRel_cosetInd_mul
-- name    : GlobalTheory.IwahoriRel.cosetInd_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:36.756564+00:00
-- url     : https://prove2.me/theorems/e39a1792-92ad-59e4-a5f2-24290728b6eb
-- title:
--   Iwahori Rel: coset Ind mul
-- statement:
--   The Iwahori Rel construction uses the coset Ind mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L107-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdmissibleIrreducibleTorusCharacters.lean#L107-L122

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
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.ExponentSeparationTwistedDiscreteSeries ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r : ℕ}

theorem GlobalTheory.IwahoriRel.cosetInd_mul (t : Fin r → kˣ) {x : GL (Fin r) k} (hx : x ∈ iwahori k (Fin r)) (g : GL (Fin r) k) :
    GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd t (x * g) = GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd t g := by sorry
