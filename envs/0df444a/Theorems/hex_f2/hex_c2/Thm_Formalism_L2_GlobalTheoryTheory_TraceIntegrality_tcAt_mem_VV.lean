-- Prove2me | Theorems.hex_f2.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_tcAt_mem_VV
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_mem_VV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:48:50.356157+00:00
-- url     : https://prove2.me/theorems/f2c2cbda-1acf-5179-aa23-e49f643c1737
-- title:
--   Trace Integrality: tc At mem VV
-- statement:
--   The Trace Integrality construction uses the tc At mem VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/NfAllSelfEq.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/NfAllSelfEq.lean#L162-L167

import Definitions.hex_90.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CfMemTwId
import Definitions.hex_f9.hex_c3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_NfAllSelfEq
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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_mem_VV (v : InfinitePlace D.what₂.LL) (c : (D.mem u).C.cls 0) (x : ((D.fm u).lat 0).V) :
    tcAt CV v c x ∈ VV ℂ ((D.fm u).lam 0) := by sorry
