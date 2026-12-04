-- Prove2me | Theorems.hex_df.hex_f4.Thm_GlobalTheory_PdvKm_sDiv_indep
-- name    : GlobalTheory.PdvKm.sDiv_indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:16:44.418387+00:00
-- url     : https://prove2.me/theorems/dff43a3c-d1a3-534e-b528-aefe3b461e29
-- title:
--   Pdv Km: s Div indep
-- statement:
--   The Pdv Km construction uses the s Div indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/KernelRationalReferenceTuple.lean#L104-L108

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
variable {D : D7} (hA : ∀ u i τ, i < D.R.m → Antitone (nuT D u i τ))

theorem GlobalTheory.PdvKm.sDiv_indep (u : D.what₂.Word) (μ μ' : D.what₂.Tup) (i : ℕ) (h : i < D.R.m) (τ : D.what₂.Tau) :
    (D.chTw u μ).sDiv i τ = (D.chTw u μ').sDiv i τ := by sorry
