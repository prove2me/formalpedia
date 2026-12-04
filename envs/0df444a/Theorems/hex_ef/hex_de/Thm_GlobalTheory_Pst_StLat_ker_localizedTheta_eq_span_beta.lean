-- Prove2me | Theorems.hex_ef.hex_de.Thm_GlobalTheory_Pst_StLat_ker_localizedTheta_eq_span_beta
-- name    : GlobalTheory.Pst.StLat.ker_localizedTheta_eq_span_beta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:33:37.575755+00:00
-- url     : https://prove2.me/theorems/efdebcf0-95fa-53ea-b2c2-781e4db13df6
-- title:
--   St Lat: ker localized Theta eq span beta
-- statement:
--   The St Lat construction uses the ker localized Theta eq span beta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerPEqSpanBeta.lean#L11-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KerPEqSpanBeta.lean#L11-L51

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_b4.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_NonemptyAlgebra
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_dc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.StLat

theorem GlobalTheory.Pst.StLat.ker_localizedTheta_eq_span_beta : ∀ (l : ℕ) [Fact l.Prime] (ϖ : Per.Fl l), ϖ.untilt = ((l : ℕ) : Per.OC l) →
    Per.kerP l = Ideal.span {beta ϖ} := by sorry
