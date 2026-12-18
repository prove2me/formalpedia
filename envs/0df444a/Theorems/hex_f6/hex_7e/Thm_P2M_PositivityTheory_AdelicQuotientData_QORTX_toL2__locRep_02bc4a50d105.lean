-- Prove2me | Theorems.hex_f6.hex_7e.Thm_P2M_PositivityTheory_AdelicQuotientData_QORTX_toL2__locRep_02bc4a50d105
-- name    : P2M_PositivityTheory_AdelicQuotientData_QORTX_toL2__locRep_02bc4a50d105
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:06:20.15858+00:00
-- url     : https://prove2.me/theorems/f67ec084-7a63-544b-b1ab-d2e5e5044389
-- title:
--   P2 M Positivity Theory Adelic Quotient Data QORTX to L2  loc Rep 02bc4a50d105: P2 M Positivity Theory Adelic Quotient Data QORTX to L2  loc Rep 02bc4a50d105
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data QORTX to L2  loc Rep 02bc4a50d105 construction uses the P2 M Positivity Theory Adelic Quotient Data QORTX to L2  loc Rep 02bc4a50d105 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SameSatakeOfProjection.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SameSatakeOfProjection.lean#L29-L32

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_27.hex_75.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_KFiniteCuspForms_CuspSp
import Definitions.hex_fc.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemL2OfBoundedContinuousInvariant
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_16.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalGLLocalComponentsEventuallySatake
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_3b.hex_08.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SameSatakeOfProjection
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open scoped InnerProductSpace
open PositivityTheory.jumpWindows
open PositivityTheory PositivityTheory.AdelicQuotientData PositivityTheory.AdelicQuotientData.QORTX
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {μ : Measure (GA E a)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem P2M_PositivityTheory_AdelicQuotientData_QORTX_toL2__locRep_02bc4a50d105 {π : CuspSub E a} (hm : ∀ φ ∈ π.V, MemL2Quotient (latticeGL E a) μ φ.1) (w : Pl E)
    (g : GL (Fin a) (w.adicCompletion E)) (x : π.V) :
    toL2ₗ μ π.V hm (π.locRep w g x) = rhoL μ w g (toL2ₗ μ π.V hm x) := by sorry

alias «PositivityTheory».«AdelicQuotientData».«QORTX».«toL2ₗ_locRep» := P2M_PositivityTheory_AdelicQuotientData_QORTX_toL2__locRep_02bc4a50d105
