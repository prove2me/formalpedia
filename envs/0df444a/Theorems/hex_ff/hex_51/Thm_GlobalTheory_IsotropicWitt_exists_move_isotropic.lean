-- Prove2me | Theorems.hex_ff.hex_51.Thm_GlobalTheory_IsotropicWitt_exists_move_isotropic
-- name    : GlobalTheory.IsotropicWitt.exists_move_isotropic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:40:56.950396+00:00
-- url     : https://prove2.me/theorems/ff51b3db-cb75-5f5f-a7ad-d360b67f31a6
-- title:
--   Isotropic Witt: exists move isotropic
-- statement:
--   The Isotropic Witt construction uses the exists move isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L40-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicVectorRationalOrbit.lean#L40-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
import Definitions.hex_84.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorRationalOrbit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.IsotropicWitt.exists_move_isotropic (hc : ∀ a, c (c a) = a) (hK : ∀ i j, c (K j i) = K i j) (hdet : K.det ≠ 0)
    (x x' : Fin M → A) (hx : x ≠ 0) (hx' : x' ≠ 0) (hxx : hform c K x x = 0) (hxx' : hform c K x' x' = 0) :
    ∃ g ∈ UJ c K, (g : Matrix (Fin M) (Fin M) A) *ᵥ x = x' := by sorry
