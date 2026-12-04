-- Prove2me | Theorems.hex_f5.hex_ab.Thm_P2M_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg__04cb15bd8d2a
-- name    : P2M_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg__04cb15bd8d2a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:51:04.864164+00:00
-- url     : https://prove2.me/theorems/f5abf093-2ed5-58ce-b2e8-116174a24f46
-- title:
--   P2 M Positivity Theory Rg Rs Parabolic Projection mul Chi abs C neg  04cb15bd8d2a: P2 M Positivity Theory Rg Rs Parabolic Projection mul Chi abs C neg  04cb15bd8d2a
-- statement:
--   The P2 M Positivity Theory Rg Rs Parabolic Projection mul Chi abs C neg  04cb15bd8d2a construction uses the P2 M Positivity Theory Rg Rs Parabolic Projection mul Chi abs C neg  04cb15bd8d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PProjA.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PProjA.lean#L21-L24

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_a7.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpTwA
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem P2M_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg__04cb15bd8d2a (n : ℕ) (z : ℂ) (φ : Sm E n) :
    mulChi n (Model.absC E z) (mulChi n (Model.absC E (-z)) φ) = φ := by sorry

alias «PositivityTheory».«Rg».«Rs».«ParabolicProjection».«mulChi_absC_neg'» := P2M_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg__04cb15bd8d2a
