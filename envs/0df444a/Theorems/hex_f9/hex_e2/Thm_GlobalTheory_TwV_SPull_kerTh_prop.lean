-- Prove2me | Theorems.hex_f9.hex_e2.Thm_GlobalTheory_TwV_SPull_kerTh_prop
-- name    : GlobalTheory.TwV.SPull.kerTh_prop
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:44:59.5253+00:00
-- url     : https://prove2.me/theorems/f9e2b516-49f7-5fc7-a6e8-36d9951a20c3
-- title:
--   SPull: ker Th prop
-- statement:
--   The SPull construction uses the ker Th prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaKernelFunctionAdelicPointsEqPullbackClassKe.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThetaKernelFunctionAdelicPointsEqPullbackClassKe.lean#L56-L61

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_6c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryPeriodNeZeroAndLatticeLawsStatement
import Definitions.hex_6e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPosBadPrimesNoConjugatePairStatement
import Definitions.hex_01.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedLatticesTwoClassesAdmissibleStatement
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalIsometryOrthonormalMatrixUnitaryStatement
import Definitions.hex_e9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeTranslateEqImageClassLatticeStatement
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumRationalTranslatesVsClassesStatement
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumPairClassesHasReaderLevelStatement
import Definitions.hex_a0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConsecutiveClassesKernelEqKernelFunctionTransporStatement
import Definitions.hex_30.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaKernelFunctionAdelicPointsEqPullbackClassKe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.SPull
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.UG Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwU GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.SPull.kerTh_prop {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) {a b : ℕ}
    (SS : Finset (HeightOneSpectrum (𝓞 D.host.E))) (cl : ℕ) (N : Submodule (𝓞 D.host.E) (Fin a → D.host.E))
    (N' : Submodule (𝓞 D.host.E) (Fin b → D.host.E)) (Ξ Ξ' : Formalism.L2.Col.HomE D.host.E a b → ℂ) (k k' : ℂ)
    (h : ∀ x, k * Ξ x = k' * Ξ' x) (z : TaylorLogMetric.VC D a b) :
    k * kerTh B χ SS cl N N' Ξ z = k' * kerTh B χ SS cl N N' Ξ' z := by sorry
