-- Prove2me | Theorems.hex_fc.hex_cd.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_locBasis_of_isBasisAt
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.locBasis_of_isBasisAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:33:08.858886+00:00
-- url     : https://prove2.me/theorems/fccd0f4d-891f-5e85-bc37-99d8c3c7ba8d
-- title:
--   Trace Integrality: loc Basis of is Basis At
-- statement:
--   The Trace Integrality construction uses the loc Basis of is Basis At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CoeffMemOfIntSpanAt.lean#L181-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/CoeffMemOfIntSpanAt.lean#L181-L193

import Definitions.hex_1c.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdLinkOfArchimedean
import Definitions.hex_a2.hex_53.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BcBasisApply
import Mathlib
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Definitions.hex_43.hex_4e.Def_Formalism_LocalToGlobal_Columns_TwistedLocalisationComparable
import Definitions.hex_a9.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CoeffMemOfIntSpanAt
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.locBasis_of_isBasisAt (c : (D.mem u).C.cls 0) (τ : D.what₂.Tau) (w : D.what₂.places.Pl) (B : GL (Fin (D.R.N 0)) D.what₂.LL)
    (hB : IsBasisAt (D.plEq w) (MQ CV c τ) B) :
    LocBasis D w (CV.Q c τ) (CV.eQ c τ) (B : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.what₂.LL) := by sorry
