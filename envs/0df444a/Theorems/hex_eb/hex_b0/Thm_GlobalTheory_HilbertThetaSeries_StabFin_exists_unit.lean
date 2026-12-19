-- Prove2me | Theorems.hex_eb.hex_b0.Thm_GlobalTheory_HilbertThetaSeries_StabFin_exists_unit
-- name    : GlobalTheory.HilbertThetaSeries.StabFin.exists_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:15:09.835958+00:00
-- url     : https://prove2.me/theorems/ebb07d08-875f-5822-b253-9b4611aa7e51
-- title:
--   Stab Fin: exists unit
-- statement:
--   The Stab Fin construction uses the exists unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/StabilizerEqScalarMulCongruenceMulFinset.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/StabilizerEqScalarMulCongruenceMulFinset.lean#L35-L42

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_e1.hex_dc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_FiniteNarrowIdeleClassesAndUnitsModSquares
import Definitions.hex_62.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_MaximalCompactGL2FiniteAdeleCharacterization
import Definitions.hex_11.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_StabilizerEqScalarMulCongruenceMulFinset
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2f.hex_51.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_unit
import Theorems.hex_4b.hex_58.Thm_Formalism_HC_D7_exists_unit
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_LineFinite_exists_unit
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_16.hex_69.Thm_GlobalTheory_MemLoc_LogEx_exists_unit
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_fe.hex_82.Thm_GlobalTheory_SimilUnit_IsVal_exists_unit
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_95.hex_37.Thm_GlobalTheory_TransferCompare_BoundedDenominators_exists_unit
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
import Theorems.hex_76.hex_b6.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_unit
import Theorems.hex_e2.hex_04.Thm_Reformulated_AutPerF_IsPrimitive_exists_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.StabFin
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.StabFin.exists_unit {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x = 1) (hx : x ≠ 0) :
    ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) = x := by sorry
