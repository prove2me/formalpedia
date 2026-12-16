-- Prove2me | Theorems.hex_fa.hex_e4.Thm_GlobalTheory_JSW_NzSphRam_diagPow_eq_tD
-- name    : GlobalTheory.JSW.NzSphRam.diagPow_eq_tD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:11:54.439097+00:00
-- url     : https://prove2.me/theorems/fae4c402-778e-5895-8648-6a28fb6f44f3
-- title:
--   Nz Sph Ram: diag Pow eq t D
-- statement:
--   The Nz Sph Ram construction uses the diag Pow eq t D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSphericalWhittakerTorusElementNeZero.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSphericalWhittakerTorusElementNeZero.lean#L22-L28

import Mathlib
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_73.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericalCuspFormWhittakerNeZero
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_3c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SphericalWhittakerDiagonalShiftRamifiedCharacterStatement
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledLocalCharacterUnitConductorConductorExponeStatement
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSphericalWhittakerTorusElementNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.NzSphRam
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.MultiplicityOne GlobalTheory.JSW.NzSph
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.JSW.NzSphRam.diagPow_eq_tD {K : Type} [Field K] {n : ℕ} (ϖ : Kˣ) (l : Fin n → ℕ) :
    GlobalTheory.JSW.diagPow ϖ l = GlobalTheory.IwaCell.tD ϖ (fun i => ((l i : ℕ) : ℤ)) := by sorry
