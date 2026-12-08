-- Prove2me | Theorems.hex_ed.hex_9b.Thm_PositivityTheory_Rg_Sw_Glob_DHolH_iF_zero
-- name    : PositivityTheory.Rg.Sw.Glob.DHolH.iF_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T06:46:15.237087+00:00
-- url     : https://prove2.me/theorems/ed9b14d4-2552-554b-a058-ba28d37e9048
-- title:
--   DHol H: i F zero
-- statement:
--   The DHol H construction uses the i F zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferentiableOnAvg.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DifferentiableOnAvg.lean#L26-L27

import Definitions.hex_f7.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_IntegrableAbsThetaToReal
import Definitions.hex_e4.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferentiableOnAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ComplexConjugate TensorProduct ENNReal Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn GlobalTheory.SiegelFormula
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DHolH
variable {D : D7} {n : ℕ} {V : HSp D}

theorem PositivityTheory.Rg.Sw.Glob.DHolH.iF_zero (f : ℂ → Mx D V.rank n → ℂ) : iF f 0 = f := by sorry
