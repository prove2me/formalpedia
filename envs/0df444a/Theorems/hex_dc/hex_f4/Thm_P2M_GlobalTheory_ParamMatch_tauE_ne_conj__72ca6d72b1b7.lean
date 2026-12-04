-- Prove2me | Theorems.hex_dc.hex_f4.Thm_P2M_GlobalTheory_ParamMatch_tauE_ne_conj__72ca6d72b1b7
-- name    : P2M_GlobalTheory_ParamMatch_tauE_ne_conj__72ca6d72b1b7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:13:22.745598+00:00
-- url     : https://prove2.me/theorems/dcf46bd4-6a7c-5606-9072-078929dc8411
-- title:
--   P2 M Global Theory Param Match tau E ne conj  72ca6d72b1b7: P2 M Global Theory Param Match tau E ne conj  72ca6d72b1b7
-- statement:
--   The P2 M Global Theory Param Match tau E ne conj  72ca6d72b1b7 construction uses the P2 M Global Theory Param Match tau E ne conj  72ca6d72b1b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscreteSeriesOddRankGap.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiscreteSeriesOddRankGap.lean#L89-L99

import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_ed.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjLemmas
import Definitions.hex_69.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesOddRankGap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory.LiftRows
noncomputable section
open GlobalTheory GlobalTheory.ParamMatch
open Formalism.FrobeniusOrbits

theorem P2M_GlobalTheory_ParamMatch_tauE_ne_conj__72ca6d72b1b7 {D : D7} (τ ρ : D.what₂.Tau) : tauE D τ ≠ (starRingEnd ℂ).comp (tauE D ρ) := by sorry

alias «GlobalTheory».«ParamMatch».«tauE_ne_conj'» := P2M_GlobalTheory_ParamMatch_tauE_ne_conj__72ca6d72b1b7
