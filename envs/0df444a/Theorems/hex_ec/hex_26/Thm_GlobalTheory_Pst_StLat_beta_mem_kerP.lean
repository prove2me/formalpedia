-- Prove2me | Theorems.hex_ec.hex_26.Thm_GlobalTheory_Pst_StLat_beta_mem_kerP
-- name    : GlobalTheory.Pst.StLat.beta_mem_kerP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:32:41.726802+00:00
-- url     : https://prove2.me/theorems/ec26d586-f799-51a6-b2b8-ce6b004869ad
-- title:
--   St Lat: beta mem ker P
-- statement:
--   The St Lat construction uses the beta mem ker P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisLogTeichmullerRatioEqAddKummer.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisLogTeichmullerRatioEqAddKummer.lean#L17-L23

import Mathlib
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummer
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
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Pst.StLat.beta_mem_kerP (ϖ : Per.Fl l) (hu : ϖ.untilt = ((l : ℕ) : Per.OC l)) : beta ϖ ∈ Per.kerP l := by sorry
