-- Prove2me | Theorems.hex_e6.hex_9f.Thm_GlobalTheory_RowEx_DatTw_not_overP_pde
-- name    : GlobalTheory.RowEx.DatTw.not_overP_pde
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T23:49:56.40297+00:00
-- url     : https://prove2.me/theorems/e69f79bf-91f9-5747-9b22-8b03be7fe4a9
-- title:
--   Dat Tw: not over P pde
-- statement:
--   The Dat Tw construction uses the not over P pde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistedDataOffBaseLevel.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistedDataOffBaseLevel.lean#L42-L45

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_ef.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HoldsUIff
import Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
import Definitions.hex_2a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CopyLIntegral
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_57.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistedDataOffBaseLevel
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.RowEx GlobalTheory.RowEx.DatTw
open Formalism.L2.Host
variable {R : Ranks} (H : Host R)

theorem GlobalTheory.RowEx.DatTw.not_overP_pde {v : HeightOneSpectrum (𝓞 H.E)} (hv : ((GlobalTheory.EX.DC.q0H H : ℕ) : 𝓞 H.E) ∈ v.asIdeal) :
    ¬ OverP H H.pde v ∧ ¬ OverP H H.pde' v := by sorry
