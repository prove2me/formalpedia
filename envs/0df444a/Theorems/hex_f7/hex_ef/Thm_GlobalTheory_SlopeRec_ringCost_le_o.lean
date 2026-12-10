-- Prove2me | Theorems.hex_f7.hex_ef.Thm_GlobalTheory_SlopeRec_ringCost_le_o
-- name    : GlobalTheory.SlopeRec.ringCost_le_o
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T11:57:25.607741+00:00
-- url     : https://prove2.me/theorems/f7efedce-214e-50c7-a109-647534bc871b
-- title:
--   Slope Rec: ring Cost le o
-- statement:
--   The Slope Rec construction uses the ring Cost le o property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsIsDeepOfField.lean#L79-L82

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
variable (T : CoreJ D) (j : ℕ) {l : Level T.Q.H} (Xo : Moduli (T.Q.Dw j) l) (c : Coeff l)
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r)
variable {Q T j Xo c U dict}

theorem GlobalTheory.SlopeRec.ringCost_le_o {K : Type} [Field K] [NumberField K]
    (hs : Real.log (Module.finrank ℚ K) ≤ (numAt Q j).dP ∧ Real.log (rootDiscr K) ≤ (numAt Q j).rP) :
    GlobalTheory.IndefiniteRowSideFullHecke.HalfLatticeTypes.ringCost K ≤ (numAt Q j).o := by sorry
