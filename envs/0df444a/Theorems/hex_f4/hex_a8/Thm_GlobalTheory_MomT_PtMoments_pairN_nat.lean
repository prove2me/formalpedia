-- Prove2me | Theorems.hex_f4.hex_a8.Thm_GlobalTheory_MomT_PtMoments_pairN_nat
-- name    : GlobalTheory.MomT.PtMoments.pairN_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:18:06.782764+00:00
-- url     : https://prove2.me/theorems/f4a80ad0-adf6-5a1f-96c1-b54091315513
-- title:
--   Pt Moments: pair N nat
-- statement:
--   The Pt Moments construction uses the pair N nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L284-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousToZModComp.lean#L284-L296

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])

theorem GlobalTheory.MomT.PtMoments.pairN_nat {D : D7} {N N' r : ℕ} (Ω : ℂ_[p]) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (y : Matrix (Fin N') (Fin N) D.host.E) (c : Fin r → ℕ) :
    TaylorLogMetric.pairN D lam Ω b y (fun i => (c i : ℤ_[p])) =
      Ω⁻¹ * TaylorLogMetric.lamC lam (D.host.φ₀ ((TaylorLogMetric.hYY D y (∑ i, (c i : D.host.E) • b i) : D.host.K) : D.host.E)) := by sorry
