-- Prove2me | Theorems.hex_ef.hex_e2.Thm_GlobalTheory_T_exists_splitPlaceHermitianSpace_notMem_finset
-- name    : GlobalTheory.T.exists_splitPlaceHermitianSpace_notMem_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:26:32.178766+00:00
-- url     : https://prove2.me/theorems/efe2d71c-033e-5596-8b74-2175d60ee997
-- title:
--   T: exists split Place Hermitian Space not Mem finset
-- statement:
--   The T construction uses the exists split Place Hermitian Space not Mem finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliarySplitPlaceNotMemFinsetStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAuxiliarySplitPlaceNotMemFinsetStatement.lean#L12-L13

import Mathlib
import Definitions.hex_66.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetAlt
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_4f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAuxiliarySplitPlaceNotMemFinsetStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_splitPlaceHermitianSpace_notMem_finset : ∀ (D : D7) (V : HSp D) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))), ∃ U : AuxiliaryPlaceHermitianSpace V, U.u ∉ S := by sorry
