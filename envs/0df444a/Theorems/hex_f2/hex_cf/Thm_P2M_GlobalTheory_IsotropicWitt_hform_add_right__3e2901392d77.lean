-- Prove2me | Theorems.hex_f2.hex_cf.Thm_P2M_GlobalTheory_IsotropicWitt_hform_add_right__3e2901392d77
-- name    : P2M_GlobalTheory_IsotropicWitt_hform_add_right__3e2901392d77
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:27:17.784939+00:00
-- url     : https://prove2.me/theorems/f2cfb901-b515-5ab1-b9b9-16145ee6552d
-- title:
--   P2 M Global Theory Isotropic Witt hform add right  3e2901392d77: P2 M Global Theory Isotropic Witt hform add right  3e2901392d77
-- statement:
--   The P2 M Global Theory Isotropic Witt hform add right  3e2901392d77 construction uses the P2 M Global Theory Isotropic Witt hform add right  3e2901392d77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L37-L38

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
import Definitions.hex_84.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IsotropicWitt
open Formalism.UG GlobalTheory.WittTransitivity
variable {A : Type} [Field A] [CharZero A] (c : A →+* A) {M : ℕ} (K : Matrix (Fin M) (Fin M) A)

theorem P2M_GlobalTheory_IsotropicWitt_hform_add_right__3e2901392d77 (x y z : Fin M → A) : hform c K x (y + z) = hform c K x y + hform c K x z := by sorry

alias «GlobalTheory».«IsotropicWitt».«hform_add_right'» := P2M_GlobalTheory_IsotropicWitt_hform_add_right__3e2901392d77
