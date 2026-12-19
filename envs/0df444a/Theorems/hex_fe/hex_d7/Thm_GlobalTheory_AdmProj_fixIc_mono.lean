-- Prove2me | Theorems.hex_fe.hex_d7.Thm_GlobalTheory_AdmProj_fixIc_mono
-- name    : GlobalTheory.AdmProj.fixIc_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:50:17.008013+00:00
-- url     : https://prove2.me/theorems/fed7c9e0-2000-5eca-9718-e38f39af523e
-- title:
--   Adm Proj: fix Ic mono
-- statement:
--   The Adm Proj construction uses the fix Ic mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdmissibleHeckeProjectionNonvanishing.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdmissibleHeckeProjectionNonvanishing.lean#L23-L24

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFROfIsLamF
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_96.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamFR2
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyPolyOfStable
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerBettiModuleFreeFinite
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesRingHomPadicAlgCl
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdmissibleHeckeProjectionNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.CyclotomicQExpansion GlobalTheory.KummerEisensteinGalois GlobalTheory.K4
open scoped TensorProduct MatrixGroups Matrix
open GlobalTheory.LambdaValuationPowers
noncomputable section
open GlobalTheory GlobalTheory.AdmProj

theorem GlobalTheory.AdmProj.fixIc_mono {l : ℕ} [Fact l.Prime] {c c' : Coef l} (h : c.O ≤ c'.O) {x : Qbar l} (hx : FixIc c x) : FixIc c' x := by sorry
