-- Prove2me | Theorems.hex_f6.hex_5b.Thm_GlobalTheory_LocLanglands_TemperedRec_tempered_lpSum
-- name    : GlobalTheory.LocLanglands.TemperedRec.tempered_lpSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:21:19.964279+00:00
-- url     : https://prove2.me/theorems/f65bb0be-3214-5794-b160-9bd4242f1c5d
-- title:
--   Tempered Rec: tempered lp Sum
-- statement:
--   The Tempered Rec construction uses the tempered lp Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedRepTemperedParameter.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TemperedRepTemperedParameter.lean#L18-L18

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedDirectSumStatement
import Definitions.hex_2d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedSpecialOfUnitEigenStatement
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrreducibleWdEigenEqualNormStatement
import Definitions.hex_1c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharacterEigenProductStatement
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentSumTemperedStatement
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0e.hex_66.Thm_GlobalTheory_WeilDeligne_WD_tempered_lpSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands
open GlobalTheory.LocLanglands.TemperedRec

theorem GlobalTheory.LocLanglands.TemperedRec.tempered_lpSum : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (x y : WD h), x.tempered → y.tempered → (x.lpSum y).tempered := by sorry
