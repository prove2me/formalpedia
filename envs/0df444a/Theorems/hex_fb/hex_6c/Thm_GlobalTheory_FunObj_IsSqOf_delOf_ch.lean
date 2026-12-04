-- Prove2me | Theorems.hex_fb.hex_6c.Thm_GlobalTheory_FunObj_IsSqOf_delOf_ch
-- name    : GlobalTheory.FunObj.IsSqOf.delOf_ch
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:35:05.358797+00:00
-- url     : https://prove2.me/theorems/fb6c7017-9495-53da-86c4-e2795237b617
-- title:
--   Is Sq Of: del Of ch
-- statement:
--   The Is Sq Of construction uses the del Of ch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L363-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FinitePrimesUnder.lean#L363-L369

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7e.hex_67.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafHypothesesConst
import Definitions.hex_6c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOfBalanced
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField Polynomial
open scoped Pointwise nonZeroDivisors
open Formalism.DivisionValues (vw)
open Formalism.PairingDivisionLocalBalance (wt)
open Formalism.L2.Host (HChar embTau)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples
open GlobalTheory GlobalTheory.FunObj
open SqNum
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
open GlobalTheory.FunObj.IsSqOf
variable {W : G.Weil} {B : Frames G} {ρ : RealMatch W} {C : ℝ} {μ₀ : T} {μ : Formalism.PairingDivisionLocalBalance.Pl D.what₂.LL → T}
  {rq zA zA' zT zTd gT ch N0 Sd Se dl Bw} (h : IsSqOf W B ρ C μ₀ μ rq zA zA' zT zTd gT ch N0 Sd Se dl Bw)
include h

theorem GlobalTheory.FunObj.IsSqOf.delOf_ch {l : ℕ} (hl : l.Prime) {w : Formalism.PairingDivisionLocalBalance.Pl D.what₂.LL} (hw : (l : 𝓞 D.what₂.LL) ∈ w.asIdeal) :
    delOf L (ch w) = L.C.delAt l := by sorry
