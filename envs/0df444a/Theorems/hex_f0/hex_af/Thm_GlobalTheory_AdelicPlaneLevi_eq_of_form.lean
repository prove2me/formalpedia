-- Prove2me | Theorems.hex_f0.hex_af.Thm_GlobalTheory_AdelicPlaneLevi_eq_of_form
-- name    : GlobalTheory.AdelicPlaneLevi.eq_of_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T22:58:23.373608+00:00
-- url     : https://prove2.me/theorems/f0af317e-3572-590f-8653-ff44d9bd04ca
-- title:
--   Adelic Plane Levi: eq of form
-- statement:
--   The Adelic Plane Levi construction uses the eq of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean#L56-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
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
noncomputable section
open GlobalTheory GlobalTheory.AdelicPlaneLevi
open Matrix
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)

theorem GlobalTheory.AdelicPlaneLevi.eq_of_form (M N : Matrix (Fin n) (Fin n) R)
    (h : ∀ u v : Fin n → R, u ⬝ᵥ M *ᵥ (fun i => c (v i)) = u ⬝ᵥ N *ᵥ (fun i => c (v i))) : M = N := by sorry
