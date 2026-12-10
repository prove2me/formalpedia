-- Prove2me | Theorems.hex_ed.hex_51.Thm_GlobalTheory_LatSign_sgnW_finTens
-- name    : GlobalTheory.LatSign.sgnW_finTens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:56:51.529648+00:00
-- url     : https://prove2.me/theorems/ed5132ca-c5a1-5fe8-96d2-55b64b81c2cd
-- title:
--   Lat Sign: sgn W fin Tens
-- statement:
--   The Lat Sign construction uses the sgn W fin Tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L152-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergFixesLatticeVacuumPeriodLattice.lean#L152-L165

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_93.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntSubIsLattice
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFixesLatticeVacuumPeriodLattice
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LatSign
variable {D : D7}
open GlobalTheory.LatVac GlobalTheory.VacSign

theorem GlobalTheory.LatSign.sgnW_finTens {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {S T : HSp D} (w : D.host.E)
    (γ : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    sgnW ψ (incA D w) (finTens 1 γ : WO S T) =
      Complex.exp (Real.pi * Complex.I * ((Algebra.trace ℚ D.host.E (D.host.xi0 * hRat S T γ (w • γ)) : ℚ) : ℂ)) := by sorry
